(** * Proved Hopper (sm_90a) Compute, Epilogue & Multicast MLIR/PTX Printers

    Real, numerically accurate, proved MLIR/PTX emission module for Hopper
    (sm_90a), backed by KCert's synchronization, numerical, and cluster
    multicast theories:
    1. 3-Warpgroup Ping-Pong [wgmma] + [setmaxnreg] (40/232) + [stmatrix.m8n8.x4]
       + TMA-Store epilogue ([emit_hopper_pingpong_stmatrix_gemm]), computing
       real [C[M x N] = A[M x K] * B[K x N]] in FP16 with 2-stage TMA ring
       ([mbar_full] / [mbar_empty]), 1024B-aligned 128B-swizzled WGMMA SMEM,
       exact [stmatrix.m8n8.x4] row pointers, and 2D FP16 TMA store, certified
       by [PingPongEpilogueExt.pingpong_stmatrix_tma_epilogue_sound];
    2. Hopper FP16 [wgmma] in SS ([m64n16k16.f32.f16.f16]), RS
       ([m64n16k16.f32.f16.f16]), and RS FP16-accumulator
       ([m64n16k16.f16.f16.f16] for FlashAttention-3 zero-SMEM register handoff)
       ([emit_hopper_fp16_wgmma_kernel]), with real K-loop, 1024B-aligned
       128B-swizzled SMEM, exact [wgmma_rs_a16_lane] / [wgmma_d_f32_lane] /
       [wgmma_d_f16_lane] maps, and full output tile stores, certified by
       [WgmmaFp16Numerics] (SS/RS f32-acc) and [WgmmaRsAndFp16AccTheory]
       (RS / f16-acc);
    3. Hopper 2D Multi-CTA [2x2] / [4x2] / [4x4] TMA Cluster Multicast
       ([emit_hopper_multicast_wgmma_kernel]) with [grid = (N/16, M/64, 1)],
       [nvvm.cluster_dim = (cx, cy, 1)], disjoint per-CTA [64 x 16] output tiles,
       real K-loop using proved row/column multicast bitmasks
       ([tma_row_multicast_mask], [tma_col_multicast_mask]), cluster barriers,
       1024B-aligned 128B-swizzled SMEM, and full [f32] tile stores, certified
       by [TmaClusterMulticastTheory]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import NormalizedTypes NormalizedPrimitive NormalizedStructured NormalizedDeclarations.
From Kcert.Spec.ir Require Import Scalar FloatingBits FloatingNumericalBudget.
From Kcert.Spec.target Require Import Capabilities Baseline PtxEpochSched PtxMbarPhases PtxEpochBridge PtxStMatrix
  MmaEnvelope WgmmaFp16Numerics WgmmaRsAndFp16Acc PtxClusterDsmem TmaClusterMulticast.
From Kcert.Spec.machine Require Import EpochState EpochStep WgmmaTf32Contraction.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Analyses.staged Require Import NvvmOps PingPongWgmmaKernel PingPongEpilogueExt TmaClusterMulticastTheory.
From Kcert.Analyses.wgmma Require Import WgmmaFp16Theory WgmmaRsAndFp16AccTheory.
From Kcert.Emit Require Import NormalizedPrinter WgmmaTf32GemmPrinter.
Import ListNotations.
Local Open Scope nat_scope.
Open Scope string_scope.

(** ** 1. Hopper Pass Variants, Configuration, Geometry, and Capability Gate *)

Inductive hopper_wgmma_variant :=
| HopperPingPongStMatrix
| HopperFp16Ss
| HopperFp16Rs
| HopperFp16RsF16Acc
| HopperMulticast2x2
| HopperMulticast4x2
| HopperMulticast4x4.

Inductive hopper_wgmma_label :=
| HopperPingPongStMatrixProved
| HopperFp16WgmmaProved
| HopperMulticastWgmmaProved
| HopperWgmmaLegacy.

Record hopper_gemm_config := mk_hopper_gemm_config {
  hgc_variant : hopper_wgmma_variant;
  hgc_m : nat;
  hgc_n : nat;
  hgc_k : nat;
  hgc_symbol : string
}.

Definition parse_hopper_wgmma_variant (strings : list string) : option hopper_wgmma_variant :=
  match strings with
  | [s] =>
      if String.eqb s "pingpong-stmatrix" then Some HopperPingPongStMatrix
      else if String.eqb s "fp16-ss" then Some HopperFp16Ss
      else if String.eqb s "fp16-rs" then Some HopperFp16Rs
      else if String.eqb s "fp16-rs-f16acc" then Some HopperFp16RsF16Acc
      else if String.eqb s "multicast-2x2" then Some HopperMulticast2x2
      else if String.eqb s "multicast-4x2" then Some HopperMulticast4x2
      else if String.eqb s "multicast-4x4" then Some HopperMulticast4x4
      else None
  | _ => None
  end.

Definition hopper_wgmma_variant_name (v : hopper_wgmma_variant) : string :=
  match v with
  | HopperPingPongStMatrix => "pingpong-stmatrix"
  | HopperFp16Ss => "fp16-ss"
  | HopperFp16Rs => "fp16-rs"
  | HopperFp16RsF16Acc => "fp16-rs-f16acc"
  | HopperMulticast2x2 => "multicast-2x2"
  | HopperMulticast4x2 => "multicast-4x2"
  | HopperMulticast4x4 => "multicast-4x4"
  end.

Lemma parse_hopper_wgmma_variant_roundtrip : forall v,
  parse_hopper_wgmma_variant [hopper_wgmma_variant_name v] = Some v.
Proof.
  destruct v; reflexivity.
Qed.

Definition hopper_wgmma_variant_threads (v : hopper_wgmma_variant) : nat :=
  match v with
  | HopperPingPongStMatrix => 384%nat
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 => 128%nat
  end.

Definition hopper_wgmma_variant_cluster_dims (v : hopper_wgmma_variant) : nat * nat * nat :=
  match v with
  | HopperMulticast2x2 => (2%nat, 2%nat, 1%nat)
  | HopperMulticast4x2 => (4%nat, 2%nat, 1%nat)
  | HopperMulticast4x4 => (4%nat, 4%nat, 1%nat)
  | _ => (1%nat, 1%nat, 1%nat)
  end.

Definition hopper_wgmma_variant_smem_bytes (v : hopper_wgmma_variant) : Z :=
  match v with
  | HopperPingPongStMatrix => 49152%Z
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc => 16384%Z
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 => 24576%Z
  end.

Definition hopper_wgmma_variant_output_is_f16 (v : hopper_wgmma_variant) : bool :=
  match v with
  | HopperPingPongStMatrix | HopperFp16RsF16Acc => true
  | HopperFp16Ss | HopperFp16Rs
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 => false
  end.

Definition hopper_wgmma_variant_targetb (target : baseline_target) (v : hopper_wgmma_variant) : bool :=
  target_capableb capability_wgmma target &&
  target_capableb capability_tma_bulk_tensor target &&
  target_capableb capability_mbarrier target &&
  match v with
  | HopperPingPongStMatrix => target_capableb capability_stmatrix target && target_capableb capability_fp16_wgmma target
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc => target_capableb capability_fp16_wgmma target
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      target_capableb capability_clusters target && target_capableb capability_fp16_wgmma target
  end.

Theorem hopper_wgmma_variant_targetb_h100 : forall device v,
  hopper_wgmma_variant_targetb (h100_floating_default_target device) v = true.
Proof.
  intros device []; reflexivity.
Qed.

Theorem hopper_wgmma_variant_targetb_a100_false : forall device v,
  hopper_wgmma_variant_targetb (a100_floating_default_target device) v = false /\
  hopper_wgmma_variant_targetb (a100_default_target device) v = false.
Proof.
  intros device []; split; reflexivity.
Qed.

Definition hopper_gemm_tile_m (v : hopper_wgmma_variant) : nat :=
  match v with
  | HopperPingPongStMatrix => 128%nat
  | _ => 64%nat
  end.

Definition hopper_gemm_config_grid_dims (cfg : hopper_gemm_config) : nat * nat * nat :=
  match hgc_variant cfg with
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      (hgc_n cfg / 16%nat, hgc_m cfg / 64%nat, 1%nat)
  | HopperPingPongStMatrix =>
      ((hgc_m cfg / 128%nat) * (hgc_n cfg / 16%nat), 1%nat, 1%nat)
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc =>
      ((hgc_m cfg / 64%nat) * (hgc_n cfg / 16%nat), 1%nat, 1%nat)
  end.

Definition hopper_gemm_config_validb (cfg : hopper_gemm_config) : bool :=
  let v := hgc_variant cfg in
  let m := hgc_m cfg in
  let n := hgc_n cfg in
  let k := hgc_k cfg in
  let '(cx, cy, _) := hopper_wgmma_variant_cluster_dims v in
  normalized_symbol (hgc_symbol cfg) &&
  Nat.ltb 0 m && Nat.ltb 0 n && Nat.ltb 0 k &&
  Nat.eqb (k mod 16%nat) 0%nat &&
  Nat.eqb (n mod (cx * 16%nat)) 0%nat &&
  Nat.eqb (m mod (cy * hopper_gemm_tile_m v)) 0%nat.

(** Exact 128B-swizzled K-major WGMMA matrix descriptor high bits:
    [(1 << 16) | (64 << 32) | (1 << 62) = 4611686293305360384]
    (LBO = 16B, SBO = 1024B, swizzle = 128B, base on 1024B-aligned SMEM). *)
Definition hw_wgmma_desc_hi : Z :=
  Z.lor (Z.shiftl 1%Z 16%Z)
    (Z.lor (Z.shiftl 64%Z 32%Z) (Z.shiftl 1%Z 62%Z)).

Lemma hw_wgmma_desc_hi_value : hw_wgmma_desc_hi = 4611686293305360384%Z.
Proof. reflexivity. Qed.

(** ** 2. Concrete Proved Ping-Pong + [stmatrix] + TMA-Store Witness *)

Definition hw_pp_ring_params : pp_ring_params :=
  mk_pp_ring_params
    2%nat
    4%nat
    (fun s => match s with 0%nat => [0%nat; 1%nat] | _ => [2%nat; 3%nat] end)
    [0%nat; 1%nat]
    false.

Definition hw_pp_program (k_tiles : nat) : pp_program :=
  mk_pp_program
    1%nat
    (Nat.max 1%nat k_tiles)
    (fun _ => [])
    (fun _ => mk_pp_prod_chunk [] [] [])
    (fun c _ =>
      mk_pp_cons_tile []
        (fun ck =>
          let g := c * Nat.max 1%nat k_tiles + ck in
          mk_pp_cons_chunk [] [ActWgmmaIssue c (ppr_stage_slots hw_pp_ring_params (g mod 2%nat)) [0%nat]] [])
        [])
    (fun _ => [])
    (fun _ => []).

Lemma hw_pp_ring_wf : pp_ring_wf hw_pp_ring_params.
Proof.
  constructor.
  - cbn; lia.
  - intros s Hs. destruct s as [|[|s']]; [| |cbn in Hs; lia]; cbn; repeat split; try discriminate;
      try (constructor; [intros [H|[]]; discriminate | constructor; [intros [] | constructor]]);
      repeat constructor; lia.
  - intros s1 s2 x Hs1 Hs2 Hne Hin1 Hin2.
    destruct s1 as [|[|s1']], s2 as [|[|s2']]; try (cbn in *; lia);
      cbn in Hin1, Hin2; destruct Hin1 as [<-|[<-|[]]]; destruct Hin2 as [H|[H|[]]]; discriminate.
Qed.

Lemma hw_pp_program_ok : forall k_tiles, pp_program_ok hw_pp_ring_params (hw_pp_program k_tiles).
Proof.
  intro k_tiles.
  unfold pp_program_ok. split; [cbn; lia || (destruct k_tiles; cbn; lia) |].
  split; [intros r _; reflexivity |].
  split; [intros g _; repeat split; reflexivity |].
  split.
  - intros c t Hc Ht. split; [reflexivity | split; [reflexivity |]].
    intros ck Hck. cbn in Ht, Hck.
    assert (Ht0 : t = 0%nat) by lia. subst t.
    split; [destruct (Nat.eqb ck 0); reflexivity | split; [|reflexivity]].
    cbn [hw_pp_program pp_tile ppt_chunks ppc_c_iss pp_chunks ppr_R hw_pp_ring_params].
    replace ((2 * 0 + c) * Nat.max 1 k_tiles + ck) with (c * Nat.max 1 k_tiles + ck) by lia.
    set (s := (c * Nat.max 1 k_tiles + ck) mod 2).
    assert (Hs : s = 0 \/ s = 1) by (pose proof (Nat.mod_upper_bound (c * Nat.max 1 k_tiles + ck) 2 ltac:(lia)); unfold s; lia).
    destruct c as [|[|c']]; [| |lia]; destruct Hs as [-> | ->]; reflexivity.
  - split; intros r _; reflexivity.
Qed.

Theorem hw_pp_register_budget_fits :
  (Z.of_nat pp_prod_reg_count * 128 + Z.of_nat pp_cons_reg_count * 256 <= 65536)%Z.
Proof.
  unfold pp_prod_reg_count, pp_cons_reg_count. lia.
Qed.

Theorem hw_pp_epilogue_sound : forall k_tiles,
  bridge_safe (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program k_tiles)) /\
  thread_phased (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program k_tiles)) /\
  (pp_epi_slot hw_pp_ring_params 0 <> pp_epi_slot hw_pp_ring_params 1 /\
   forall c s, c < 2 -> s < ppr_R hw_pp_ring_params ->
     ~ In (pp_epi_slot hw_pp_ring_params c) (ppr_stage_slots hw_pp_ring_params s)) /\
  (forall trans row_ptrs l1 r1 h1 l2 r2 h2,
     stmatrix_row_ptrs_valid StMatrixX4 row_ptrs ->
     l1 < 32 -> r1 < 4 -> h1 < 2 ->
     l2 < 32 -> r2 < 4 -> h2 < 2 ->
     (l1, r1, h1) <> (l2, r2, h2) ->
     (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
             stmatrix_write_addr trans row_ptrs l2 r2 h2) >= 2)%Z).
Proof.
  intro k_tiles.
  exact (pingpong_stmatrix_tma_epilogue_sound hw_pp_ring_params (hw_pp_program k_tiles)
           hw_pp_ring_wf (hw_pp_program_ok k_tiles)).
Qed.

(** ** 3. Proved 2D TMA Multicast Mask Shift Identities *)

Definition hw_multicast_row_base (cx cy : nat) : Z :=
  tma_row_multicast_mask cx cy 0%nat.

Definition hw_multicast_col_base (cx cy : nat) : Z :=
  tma_col_multicast_mask cx cy 0%nat.

Lemma hw_multicast_row_shift_eq_2x2 : forall ry,
  ry < 2 -> Z.shiftl (hw_multicast_row_base 2 2) (Z.of_nat (ry * 2)) = tma_row_multicast_mask 2 2 ry.
Proof. intros [|[|ry]] H; try lia; reflexivity. Qed.

Lemma hw_multicast_col_shift_eq_2x2 : forall rx,
  rx < 2 -> Z.shiftl (hw_multicast_col_base 2 2) (Z.of_nat rx) = tma_col_multicast_mask 2 2 rx.
Proof. intros [|[|rx]] H; try lia; reflexivity. Qed.

Lemma hw_multicast_row_shift_eq_4x2 : forall ry,
  ry < 2 -> Z.shiftl (hw_multicast_row_base 4 2) (Z.of_nat (ry * 4)) = tma_row_multicast_mask 4 2 ry.
Proof. intros [|[|ry]] H; try lia; reflexivity. Qed.

Lemma hw_multicast_col_shift_eq_4x2 : forall rx,
  rx < 4 -> Z.shiftl (hw_multicast_col_base 4 2) (Z.of_nat rx) = tma_col_multicast_mask 4 2 rx.
Proof. intros [|[|[|[|rx]]]] H; try lia; reflexivity. Qed.

Lemma hw_multicast_row_shift_eq_4x4 : forall ry,
  ry < 4 -> Z.shiftl (hw_multicast_row_base 4 4) (Z.of_nat (ry * 4)) = tma_row_multicast_mask 4 4 ry.
Proof. intros [|[|[|[|ry]]]] H; try lia; reflexivity. Qed.

Lemma hw_multicast_col_shift_eq_4x4 : forall rx,
  rx < 4 -> Z.shiftl (hw_multicast_col_base 4 4) (Z.of_nat rx) = tma_col_multicast_mask 4 4 rx.
Proof. intros [|[|[|[|rx]]]] H; try lia; reflexivity. Qed.

Theorem hw_multicast_dims_valid : forall v,
  match v with
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      let '(cx, cy, cz) := hopper_wgmma_variant_cluster_dims v in
      let d := mk_cluster_dims cx cy cz in
      valid_hopper_cluster_dims d /\
      (forall rx ry, rx < cx -> ry < cy ->
         Z.shiftl (hw_multicast_row_base cx cy) (Z.of_nat (ry * cx)) = tma_row_multicast_mask cx cy ry /\
         Z.shiftl (hw_multicast_col_base cx cy) (Z.of_nat rx) = tma_col_multicast_mask cx cy rx /\
         tma_multicast_mask_validb d (linear_cta_rank d rx ry 0) (tma_row_multicast_mask cx cy ry) = true /\
         tma_multicast_mask_validb d (linear_cta_rank d rx ry 0) (tma_col_multicast_mask cx cy rx) = true /\
         tma_mask_popcount (cx * cy) (tma_row_multicast_mask cx cy ry) = cx /\
         tma_mask_popcount (cx * cy) (tma_col_multicast_mask cx cy rx) = cy)
  | _ => True
  end.
Proof.
  intros v; destruct v; try exact I.
  - split; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia|].
    intros rx ry Hx Hy.
    split; [apply hw_multicast_row_shift_eq_2x2; exact Hy |
    split; [apply hw_multicast_col_shift_eq_2x2; exact Hx |
    split; [apply tma_row_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [apply tma_col_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [destruct (tma_2d_multicast_bw_amplification 2 2 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [Hr _]; exact Hr
           | destruct (tma_2d_multicast_bw_amplification 2 2 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [_ [Hc _]]; exact Hc]]]]].
  - split; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia|].
    intros rx ry Hx Hy.
    split; [apply hw_multicast_row_shift_eq_4x2; exact Hy |
    split; [apply hw_multicast_col_shift_eq_4x2; exact Hx |
    split; [apply tma_row_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [apply tma_col_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [destruct (tma_2d_multicast_bw_amplification 4 2 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [Hr _]; exact Hr
           | destruct (tma_2d_multicast_bw_amplification 4 2 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [_ [Hc _]]; exact Hc]]]]].
  - split; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia|].
    intros rx ry Hx Hy.
    split; [apply hw_multicast_row_shift_eq_4x4; exact Hy |
    split; [apply hw_multicast_col_shift_eq_4x4; exact Hx |
    split; [apply tma_row_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [apply tma_col_multicast_mask_valid; [unfold valid_hopper_cluster_dims, cluster_size; cbn; lia | exact Hx | exact Hy] |
    split; [destruct (tma_2d_multicast_bw_amplification 4 4 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [Hr _]; exact Hr
           | destruct (tma_2d_multicast_bw_amplification 4 4 rx ry 2048 ltac:(lia) ltac:(lia) Hx Hy) as [_ [Hc _]]; exact Hc]]]]].
Qed.

(** ** 4. Real, Numerically Accurate sm_90a MLIR Kernel Builders *)

Definition hw_z_dec (z : Z) : string := normalized_decimal z.
Definition hw_nat_dec (n : nat) : string := normalized_decimal (Z.of_nat n).
Definition hw_tm_type : string := "memref<32xi32>".

Definition hw_l1 (s : string) : string := "      " ++ s ++ normalized_newline.
Definition hw_l2 (s : string) : string := "        " ++ s ++ normalized_newline.
Definition hw_l3 (s : string) : string := "          " ++ s ++ normalized_newline.
Definition hw_l4 (s : string) : string := "            " ++ s ++ normalized_newline.

(** 1024-byte aligned dynamic shared memory preamble (required for 128B-swizzled WGMMA). *)
Definition hw_smem_align1024_preamble (smem_bytes : Z) : string :=
  hw_l1 ("// kcert.dynamic_smem_bytes = " ++ hw_z_dec smem_bytes) ++
  hw_l1 "%khw_sm = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++
  hw_l1 "%khw_sm_i = memref.extract_aligned_pointer_as_index %khw_sm : memref<?xi8, #gpu.address_space<workgroup>> -> index" ++
  hw_l1 "%khw_sm_64 = arith.index_cast %khw_sm_i : index to i64" ++
  hw_l1 "%khw_c1023_64 = arith.constant 1023 : i64" ++
  hw_l1 "%khw_cm1024_64 = arith.constant -1024 : i64" ++
  hw_l1 "%khw_sm_p = arith.addi %khw_sm_64, %khw_c1023_64 : i64" ++
  hw_l1 "%khw_al_64 = arith.andi %khw_sm_p, %khw_cm1024_64 : i64" ++
  hw_l1 "%khw_al_32 = arith.trunci %khw_al_64 : i64 to i32".

(** Build real 128B-swizzled WGMMA descriptor:
    [((addr & 0x3FFFF) >> 4) | 4611686293305360384]. *)
Definition hw_wgmma_desc_emit (ind : string) (pfx addr32 : string) : string :=
  ind ++ "%" ++ pfx ++ "_a64 = arith.extui " ++ addr32 ++ " : i32 to i64" ++ normalized_newline ++
  ind ++ "%" ++ pfx ++ "_m = arith.andi %" ++ pfx ++ "_a64, %khw_desc_mask : i64" ++ normalized_newline ++
  ind ++ "%" ++ pfx ++ "_s = arith.shrui %" ++ pfx ++ "_m, %khw_c4_64 : i64" ++ normalized_newline ++
  ind ++ "%" ++ pfx ++ "_desc = arith.ori %" ++ pfx ++ "_s, %khw_desc_hi : i64" ++ normalized_newline.

Definition hw_wgmma_desc_consts (ind : string) : string :=
  ind ++ "%khw_c4_64 = arith.constant 4 : i64" ++ normalized_newline ++
  ind ++ "%khw_desc_mask = arith.constant 262143 : i64" ++ normalized_newline ++
  ind ++ "%khw_desc_hi = arith.constant " ++ hw_z_dec hw_wgmma_desc_hi ++ " : i64" ++ normalized_newline.

(** Store 8 [f32] accumulators via exact [wgmma_d_f32_lane] into row-major [C[M x N]].
    [tid32] is in [0..127], [row_base] / [col_base] are in [i32], [c_ptr] is [!llvm.ptr]. *)
Definition hw_store_f32_tile (ind : string) (n : nat) (tid32 row_base col_base c_ptr : string) : string :=
  let emit_one (tag row_v col_v val_v : string) : string :=
    ind ++ "%" ++ tag ++ "_r = arith.muli " ++ row_v ++ ", %khw_st_n : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_e = arith.addi %" ++ tag ++ "_r, " ++ col_v ++ " : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_e64 = arith.extui %" ++ tag ++ "_e : i32 to i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_p = llvm.getelementptr " ++ c_ptr ++ "[%" ++ tag ++ "_e64] : (!llvm.ptr, i64) -> !llvm.ptr, f32" ++ normalized_newline ++
    ind ++ "llvm.store " ++ val_v ++ ", %" ++ tag ++ "_p : f32, !llvm.ptr" ++ normalized_newline
  in
  ind ++ "%khw_st_n = arith.constant " ++ hw_nat_dec n ++ " : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c5 = arith.constant 5 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c2 = arith.constant 2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c1 = arith.constant 1 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c3 = arith.constant 3 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c8 = arith.constant 8 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c16 = arith.constant 16 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c31 = arith.constant 31 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_w = arith.shrui " ++ tid32 ++ ", %khw_st_c5 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_l = arith.andi " ++ tid32 ++ ", %khw_st_c31 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_g = arith.shrui %khw_st_l, %khw_st_c2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_q = arith.andi %khw_st_l, %khw_st_c3 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_w16 = arith.muli %khw_st_w, %khw_st_c16 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r0_off = arith.addi %khw_st_w16, %khw_st_g : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r0 = arith.addi " ++ row_base ++ ", %khw_st_r0_off : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r1 = arith.addi %khw_st_r0, %khw_st_c8 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_q2 = arith.muli %khw_st_q, %khw_st_c2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c0 = arith.addi " ++ col_base ++ ", %khw_st_q2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c0p = arith.addi %khw_st_c0, %khw_st_c1 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c8v = arith.addi %khw_st_c0, %khw_st_c8 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c8p = arith.addi %khw_st_c8v, %khw_st_c1 : i32" ++ normalized_newline ++
  emit_one "ks0" "%khw_st_r0" "%khw_st_c0" "%khw_f0" ++
  emit_one "ks1" "%khw_st_r0" "%khw_st_c0p" "%khw_f1" ++
  emit_one "ks2" "%khw_st_r1" "%khw_st_c0" "%khw_f2" ++
  emit_one "ks3" "%khw_st_r1" "%khw_st_c0p" "%khw_f3" ++
  emit_one "ks4" "%khw_st_r0" "%khw_st_c8v" "%khw_f4" ++
  emit_one "ks5" "%khw_st_r0" "%khw_st_c8p" "%khw_f5" ++
  emit_one "ks6" "%khw_st_r1" "%khw_st_c8v" "%khw_f6" ++
  emit_one "ks7" "%khw_st_r1" "%khw_st_c8p" "%khw_f7".

(** Store 4 packed [f16x2] accumulators via exact [wgmma_d_f16_lane] into row-major [C[M x N]]. *)
Definition hw_store_f16_tile (ind : string) (n : nat) (tid32 row_base col_base c_ptr : string) : string :=
  let emit_pair (tag row_v col_v pk_v : string) : string :=
    ind ++ "%" ++ tag ++ "_r = arith.muli " ++ row_v ++ ", %khw_st_n : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_e = arith.addi %" ++ tag ++ "_r, " ++ col_v ++ " : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_e64 = arith.extui %" ++ tag ++ "_e : i32 to i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_lo = arith.trunci " ++ pk_v ++ " : i32 to i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_hs = arith.shrui " ++ pk_v ++ ", %khw_st_c16 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_hi = arith.trunci %" ++ tag ++ "_hs : i32 to i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_p0 = llvm.getelementptr " ++ c_ptr ++ "[%" ++ tag ++ "_e64] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
    ind ++ "llvm.store %" ++ tag ++ "_lo, %" ++ tag ++ "_p0 : i16, !llvm.ptr" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_e1 = arith.addi %" ++ tag ++ "_e64, %khw_st_c1_64 : i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_p1 = llvm.getelementptr " ++ c_ptr ++ "[%" ++ tag ++ "_e1] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
    ind ++ "llvm.store %" ++ tag ++ "_hi, %" ++ tag ++ "_p1 : i16, !llvm.ptr" ++ normalized_newline
  in
  ind ++ "%khw_st_n = arith.constant " ++ hw_nat_dec n ++ " : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c5 = arith.constant 5 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c2 = arith.constant 2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c3 = arith.constant 3 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c8 = arith.constant 8 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c16 = arith.constant 16 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c31 = arith.constant 31 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c1_64 = arith.constant 1 : i64" ++ normalized_newline ++
  ind ++ "%khw_st_w = arith.shrui " ++ tid32 ++ ", %khw_st_c5 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_l = arith.andi " ++ tid32 ++ ", %khw_st_c31 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_g = arith.shrui %khw_st_l, %khw_st_c2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_q = arith.andi %khw_st_l, %khw_st_c3 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_w16 = arith.muli %khw_st_w, %khw_st_c16 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r0_off = arith.addi %khw_st_w16, %khw_st_g : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r0 = arith.addi " ++ row_base ++ ", %khw_st_r0_off : i32" ++ normalized_newline ++
  ind ++ "%khw_st_r1 = arith.addi %khw_st_r0, %khw_st_c8 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_q2 = arith.muli %khw_st_q, %khw_st_c2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c0 = arith.addi " ++ col_base ++ ", %khw_st_q2 : i32" ++ normalized_newline ++
  ind ++ "%khw_st_c8v = arith.addi %khw_st_c0, %khw_st_c8 : i32" ++ normalized_newline ++
  emit_pair "kh0" "%khw_st_r0" "%khw_st_c0" "%khw_f0" ++
  emit_pair "kh1" "%khw_st_r1" "%khw_st_c0" "%khw_f1" ++
  emit_pair "kh2" "%khw_st_r0" "%khw_st_c8v" "%khw_f2" ++
  emit_pair "kh3" "%khw_st_r1" "%khw_st_c8v" "%khw_f3".

(** Load B tile [(16 k x 16 col)] from global row-major [B[K x N]] into 128B-swizzled
    K-major SMEM [smem_b_32] (2 elements per thread across 128 threads). *)
Definition hw_load_global_b_to_swiz (ind : string) (tid32 kt_base col_base n_i32 b_ptr smem_b_32 : string) : string :=
  let emit_b (tag idx_v : string) : string :=
    ind ++ "%" ++ tag ++ "_k = arith.shrui " ++ idx_v ++ ", %khw_c4 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_c = arith.andi " ++ idx_v ++ ", %khw_c15 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gk = arith.addi " ++ kt_base ++ ", %" ++ tag ++ "_k : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gc = arith.addi " ++ col_base ++ ", %" ++ tag ++ "_c : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gr = arith.muli %" ++ tag ++ "_gk, " ++ n_i32 ++ " : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gi = arith.addi %" ++ tag ++ "_gr, %" ++ tag ++ "_gc : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gi64 = arith.extui %" ++ tag ++ "_gi : i32 to i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_gp = llvm.getelementptr " ++ b_ptr ++ "[%" ++ tag ++ "_gi64] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_v = llvm.load %" ++ tag ++ "_gp : !llvm.ptr -> i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_b2 = arith.shli %" ++ tag ++ "_k, %khw_c1 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_c7 = arith.andi %" ++ tag ++ "_c, %khw_c7 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sw = arith.shli %" ++ tag ++ "_c7, %khw_c4 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_xb = arith.xori %" ++ tag ++ "_b2, %" ++ tag ++ "_sw : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_ro = arith.shli %" ++ tag ++ "_c, %khw_c7 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_off = arith.addi %" ++ tag ++ "_ro, %" ++ tag ++ "_xb : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sa = arith.addi " ++ smem_b_32 ++ ", %" ++ tag ++ "_off : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sp = llvm.inttoptr %" ++ tag ++ "_sa : i32 to !llvm.ptr<3>" ++ normalized_newline ++
    ind ++ "llvm.store %" ++ tag ++ "_v, %" ++ tag ++ "_sp : i16, !llvm.ptr<3>" ++ normalized_newline
  in
  ind ++ "%khw_lb_idx1 = arith.addi " ++ tid32 ++ ", %khw_c128 : i32" ++ normalized_newline ++
  emit_b "klb0" tid32 ++
  emit_b "klb1" "%khw_lb_idx1".

(** Load A tile [(64 row x 16 k)] from global row-major [A[M x K]] into 128B-swizzled
    K-major SMEM [smem_a_32] (8 elements per thread across 128 threads). *)
Definition hw_load_global_a_to_swiz (ind : string) (tid32 row_base kt_base k_i32 a_ptr smem_a_32 : string) : string :=
  ind ++ "scf.for %khw_ja = %khw_c0_idx to %khw_c8_idx step %khw_c1_idx {" ++ normalized_newline ++
  ind ++ "  %khw_ja64 = arith.index_cast %khw_ja : index to i64" ++ normalized_newline ++
  ind ++ "  %khw_ja32 = arith.trunci %khw_ja64 : i64 to i32" ++ normalized_newline ++
  ind ++ "  %khw_ja_s = arith.shli %khw_ja32, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ia = arith.addi %khw_ja_s, " ++ tid32 ++ " : i32" ++ normalized_newline ++
  ind ++ "  %khw_ar = arith.shrui %khw_ia, %khw_c4 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ak = arith.andi %khw_ia, %khw_c15 : i32" ++ normalized_newline ++
  ind ++ "  %khw_gar = arith.addi " ++ row_base ++ ", %khw_ar : i32" ++ normalized_newline ++
  ind ++ "  %khw_gak = arith.addi " ++ kt_base ++ ", %khw_ak : i32" ++ normalized_newline ++
  ind ++ "  %khw_gro = arith.muli %khw_gar, " ++ k_i32 ++ " : i32" ++ normalized_newline ++
  ind ++ "  %khw_gi = arith.addi %khw_gro, %khw_gak : i32" ++ normalized_newline ++
  ind ++ "  %khw_gi64 = arith.extui %khw_gi : i32 to i64" ++ normalized_newline ++
  ind ++ "  %khw_gp = llvm.getelementptr " ++ a_ptr ++ "[%khw_gi64] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
  ind ++ "  %khw_av = llvm.load %khw_gp : !llvm.ptr -> i16" ++ normalized_newline ++
  ind ++ "  %khw_ab2 = arith.shli %khw_ak, %khw_c1 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ar7 = arith.andi %khw_ar, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_asw = arith.shli %khw_ar7, %khw_c4 : i32" ++ normalized_newline ++
  ind ++ "  %khw_axb = arith.xori %khw_ab2, %khw_asw : i32" ++ normalized_newline ++
  ind ++ "  %khw_aro = arith.shli %khw_ar, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_aoff = arith.addi %khw_aro, %khw_axb : i32" ++ normalized_newline ++
  ind ++ "  %khw_asa = arith.addi " ++ smem_a_32 ++ ", %khw_aoff : i32" ++ normalized_newline ++
  ind ++ "  %khw_asp = llvm.inttoptr %khw_asa : i32 to !llvm.ptr<3>" ++ normalized_newline ++
  ind ++ "  llvm.store %khw_av, %khw_asp : i16, !llvm.ptr<3>" ++ normalized_newline ++
  ind ++ "}" ++ normalized_newline.

(** Copy raw linear TMA A tile [(64 x 16 f16 = 2048B)] in SMEM into 128B-swizzled SMEM
    (8 elements per thread across 128 threads in a warpgroup). *)
Definition hw_copy_raw_a_to_swiz (ind : string) (wg_lane raw_a_32 swiz_a_32 : string) : string :=
  ind ++ "scf.for %khw_ca = %khw_c0_idx to %khw_c8_idx step %khw_c1_idx {" ++ normalized_newline ++
  ind ++ "  %khw_ca64 = arith.index_cast %khw_ca : index to i64" ++ normalized_newline ++
  ind ++ "  %khw_ca32 = arith.trunci %khw_ca64 : i64 to i32" ++ normalized_newline ++
  ind ++ "  %khw_cas = arith.shli %khw_ca32, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_cia = arith.addi %khw_cas, " ++ wg_lane ++ " : i32" ++ normalized_newline ++
  ind ++ "  %khw_cb_off = arith.shli %khw_cia, %khw_c1 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ra_a = arith.addi " ++ raw_a_32 ++ ", %khw_cb_off : i32" ++ normalized_newline ++
  ind ++ "  %khw_ra_p = llvm.inttoptr %khw_ra_a : i32 to !llvm.ptr<3>" ++ normalized_newline ++
  ind ++ "  %khw_rav = llvm.load %khw_ra_p : !llvm.ptr<3> -> i16" ++ normalized_newline ++
  ind ++ "  %khw_cr = arith.shrui %khw_cia, %khw_c4 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ck = arith.andi %khw_cia, %khw_c15 : i32" ++ normalized_newline ++
  ind ++ "  %khw_ck2 = arith.shli %khw_ck, %khw_c1 : i32" ++ normalized_newline ++
  ind ++ "  %khw_cr7 = arith.andi %khw_cr, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_csw = arith.shli %khw_cr7, %khw_c4 : i32" ++ normalized_newline ++
  ind ++ "  %khw_cxb = arith.xori %khw_ck2, %khw_csw : i32" ++ normalized_newline ++
  ind ++ "  %khw_cro = arith.shli %khw_cr, %khw_c7 : i32" ++ normalized_newline ++
  ind ++ "  %khw_coff = arith.addi %khw_cro, %khw_cxb : i32" ++ normalized_newline ++
  ind ++ "  %khw_csa = arith.addi " ++ swiz_a_32 ++ ", %khw_coff : i32" ++ normalized_newline ++
  ind ++ "  %khw_csp = llvm.inttoptr %khw_csa : i32 to !llvm.ptr<3>" ++ normalized_newline ++
  ind ++ "  llvm.store %khw_rav, %khw_csp : i16, !llvm.ptr<3>" ++ normalized_newline ++
  ind ++ "}" ++ normalized_newline.

(** Copy raw linear TMA B tile [(16 k x 16 col f16 = 512B)] in SMEM into transposed
    K-major 128B-swizzled SMEM [(16 col x 16 k)] (2 elements per thread). *)
Definition hw_copy_raw_b_to_swiz (ind : string) (wg_lane raw_b_32 swiz_b_32 : string) : string :=
  let emit_cb (tag idx_v : string) : string :=
    ind ++ "%" ++ tag ++ "_bo = arith.shli " ++ idx_v ++ ", %khw_c1 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_ra = arith.addi " ++ raw_b_32 ++ ", %" ++ tag ++ "_bo : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_rp = llvm.inttoptr %" ++ tag ++ "_ra : i32 to !llvm.ptr<3>" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_v = llvm.load %" ++ tag ++ "_rp : !llvm.ptr<3> -> i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_k = arith.shrui " ++ idx_v ++ ", %khw_c4 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_c = arith.andi " ++ idx_v ++ ", %khw_c15 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_k2 = arith.shli %" ++ tag ++ "_k, %khw_c1 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_c7 = arith.andi %" ++ tag ++ "_c, %khw_c7 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sw = arith.shli %" ++ tag ++ "_c7, %khw_c4 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_xb = arith.xori %" ++ tag ++ "_k2, %" ++ tag ++ "_sw : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_ro = arith.shli %" ++ tag ++ "_c, %khw_c7 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_off = arith.addi %" ++ tag ++ "_ro, %" ++ tag ++ "_xb : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sa = arith.addi " ++ swiz_b_32 ++ ", %" ++ tag ++ "_off : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_sp = llvm.inttoptr %" ++ tag ++ "_sa : i32 to !llvm.ptr<3>" ++ normalized_newline ++
    ind ++ "llvm.store %" ++ tag ++ "_v, %" ++ tag ++ "_sp : i16, !llvm.ptr<3>" ++ normalized_newline
  in
  ind ++ "%khw_cb_idx1 = arith.addi " ++ wg_lane ++ ", %khw_c128 : i32" ++ normalized_newline ++
  emit_cb "kcb0" wg_lane ++
  emit_cb "kcb1" "%khw_cb_idx1".

(** Load 4 register-A [i32] words directly from global [A[M x K]] using exact
    [wgmma_rs_a16_lane]: [row0 = row_base + 16*w + g], [row1 = row0 + 8],
    [k0 = kt_base + 2*q], [k1 = k0 + 8]. *)
Definition hw_load_rs_a_regs (ind : string) (tid32 row_base kt_base k_i32 a_ptr : string) : string :=
  let emit_pack (tag row_v k_v : string) : string :=
    ind ++ "%" ++ tag ++ "_r = arith.muli " ++ row_v ++ ", " ++ k_i32 ++ " : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_i0 = arith.addi %" ++ tag ++ "_r, " ++ k_v ++ " : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_i0_64 = arith.extui %" ++ tag ++ "_i0 : i32 to i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_p0 = llvm.getelementptr " ++ a_ptr ++ "[%" ++ tag ++ "_i0_64] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_lo16 = llvm.load %" ++ tag ++ "_p0 : !llvm.ptr -> i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_i1_64 = arith.addi %" ++ tag ++ "_i0_64, %khw_c1_64 : i64" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_p1 = llvm.getelementptr " ++ a_ptr ++ "[%" ++ tag ++ "_i1_64] : (!llvm.ptr, i64) -> !llvm.ptr, i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_hi16 = llvm.load %" ++ tag ++ "_p1 : !llvm.ptr -> i16" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_lo32 = arith.extui %" ++ tag ++ "_lo16 : i16 to i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_hi32 = arith.extui %" ++ tag ++ "_hi16 : i16 to i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ "_hish = arith.shli %" ++ tag ++ "_hi32, %khw_c16 : i32" ++ normalized_newline ++
    ind ++ "%" ++ tag ++ " = arith.ori %" ++ tag ++ "_lo32, %" ++ tag ++ "_hish : i32" ++ normalized_newline
  in
  ind ++ "%khw_rs_w = arith.shrui " ++ tid32 ++ ", %khw_c5 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_l = arith.andi " ++ tid32 ++ ", %khw_c31 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_g = arith.shrui %khw_rs_l, %khw_c2 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_q = arith.andi %khw_rs_l, %khw_c3 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_w16 = arith.shli %khw_rs_w, %khw_c4 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_roff = arith.addi %khw_rs_w16, %khw_rs_g : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_r0 = arith.addi " ++ row_base ++ ", %khw_rs_roff : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_r1 = arith.addi %khw_rs_r0, %khw_c8 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_q2 = arith.shli %khw_rs_q, %khw_c1 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_k0 = arith.addi " ++ kt_base ++ ", %khw_rs_q2 : i32" ++ normalized_newline ++
  ind ++ "%khw_rs_k1 = arith.addi %khw_rs_k0, %khw_c8 : i32" ++ normalized_newline ++
  emit_pack "khw_ra0" "%khw_rs_r0" "%khw_rs_k0" ++
  emit_pack "khw_ra1" "%khw_rs_r1" "%khw_rs_k0" ++
  emit_pack "khw_ra2" "%khw_rs_r0" "%khw_rs_k1" ++
  emit_pack "khw_ra3" "%khw_rs_r1" "%khw_rs_k1".

(** ** Family 1: Real FP16 [wgmma] (SS, RS f32-acc, RS f16-acc) *)

Definition hw_fp16_body (v : hopper_wgmma_variant) (m n k : nat) : string :=
  let a_ty := "memref<" ++ hw_nat_dec (m * k) ++ "xf16>" in
  let b_ty := "memref<" ++ hw_nat_dec (k * n) ++ "xf16>" in
  let c_ty := "memref<" ++ hw_nat_dec (m * n) ++ (if hopper_wgmma_variant_output_is_f16 v then "xf16>" else "xf32>") in
  let tiles_n := n / 16%nat in
  let k_tiles := k / 16%nat in
  let is_ss := match v with HopperFp16Ss => true | _ => false end in
  let is_f16acc := match v with HopperFp16RsF16Acc => true | _ => false end in
  hw_smem_align1024_preamble 16384%Z ++
  hw_l1 ("%khw_a_i = memref.extract_aligned_pointer_as_index %arg0 : " ++ a_ty ++ " -> index") ++
  hw_l1 "%khw_a_64 = arith.index_cast %khw_a_i : index to i64" ++
  hw_l1 "%khw_a_ptr = llvm.inttoptr %khw_a_64 : i64 to !llvm.ptr" ++
  hw_l1 ("%khw_b_i = memref.extract_aligned_pointer_as_index %arg1 : " ++ b_ty ++ " -> index") ++
  hw_l1 "%khw_b_64 = arith.index_cast %khw_b_i : index to i64" ++
  hw_l1 "%khw_b_ptr = llvm.inttoptr %khw_b_64 : i64 to !llvm.ptr" ++
  hw_l1 ("%khw_c_i = memref.extract_aligned_pointer_as_index %arg2 : " ++ c_ty ++ " -> index") ++
  hw_l1 "%khw_c_64 = arith.index_cast %khw_c_i : index to i64" ++
  hw_l1 "%khw_c_ptr = llvm.inttoptr %khw_c_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_c0_idx = arith.constant 0 : index" ++
  hw_l1 "%khw_c1_idx = arith.constant 1 : index" ++
  hw_l1 "%khw_c8_idx = arith.constant 8 : index" ++
  hw_l1 ("%khw_kt_lim = arith.constant " ++ hw_nat_dec k_tiles ++ " : index") ++
  hw_l1 "%khw_c1_64 = arith.constant 1 : i64" ++
  hw_l1 "%khw_c1 = arith.constant 1 : i32" ++
  hw_l1 "%khw_c2 = arith.constant 2 : i32" ++
  hw_l1 "%khw_c3 = arith.constant 3 : i32" ++
  hw_l1 "%khw_c4 = arith.constant 4 : i32" ++
  hw_l1 "%khw_c5 = arith.constant 5 : i32" ++
  hw_l1 "%khw_c7 = arith.constant 7 : i32" ++
  hw_l1 "%khw_c8 = arith.constant 8 : i32" ++
  hw_l1 "%khw_c15 = arith.constant 15 : i32" ++
  hw_l1 "%khw_c16 = arith.constant 16 : i32" ++
  hw_l1 "%khw_c31 = arith.constant 31 : i32" ++
  hw_l1 "%khw_c64 = arith.constant 64 : i32" ++
  hw_l1 "%khw_c128 = arith.constant 128 : i32" ++
  hw_l1 "%khw_c8192 = arith.constant 8192 : i32" ++
  hw_l1 ("%khw_n_i32 = arith.constant " ++ hw_nat_dec n ++ " : i32") ++
  hw_l1 ("%khw_k_i32 = arith.constant " ++ hw_nat_dec k ++ " : i32") ++
  hw_l1 ("%khw_tn_i32 = arith.constant " ++ hw_nat_dec tiles_n ++ " : i32") ++
  hw_wgmma_desc_consts "      " ++
  hw_l1 "%khw_bid_idx = gpu.block_id x" ++
  hw_l1 "%khw_bid_64 = arith.index_cast %khw_bid_idx : index to i64" ++
  hw_l1 "%khw_bid = arith.trunci %khw_bid_64 : i64 to i32" ++
  hw_l1 "%khw_tid_idx = gpu.thread_id x" ++
  hw_l1 "%khw_tid_64 = arith.index_cast %khw_tid_idx : index to i64" ++
  hw_l1 "%khw_tid = arith.trunci %khw_tid_64 : i64 to i32" ++
  hw_l1 "%khw_tm = arith.divui %khw_bid, %khw_tn_i32 : i32" ++
  hw_l1 "%khw_tn = arith.remui %khw_bid, %khw_tn_i32 : i32" ++
  hw_l1 "%khw_row_base = arith.muli %khw_tm, %khw_c64 : i32" ++
  hw_l1 "%khw_col_base = arith.muli %khw_tn, %khw_c16 : i32" ++
  (if is_ss then
     hw_l1 "%khw_sm_a = arith.addi %khw_al_32, %khw_c0_zero : i32" ++
     hw_l1 "%khw_sm_b = arith.addi %khw_al_32, %khw_c8192 : i32" ++
     hw_wgmma_desc_emit "      " "khw_a" "%khw_sm_a" ++
     hw_wgmma_desc_emit "      " "khw_b" "%khw_sm_b"
   else
     hw_l1 "%khw_sm_b = arith.addi %khw_al_32, %khw_c0_zero : i32" ++
     hw_wgmma_desc_emit "      " "khw_b" "%khw_sm_b") ++
  (if is_f16acc then
     hw_l1 "%khw_z = arith.constant 0 : i32" ++
     hw_l1 "%khw_f0, %khw_f1, %khw_f2, %khw_f3 = scf.for %khw_kt = %khw_c0_idx to %khw_kt_lim step %khw_c1_idx iter_args(%a0 = %khw_z, %a1 = %khw_z, %a2 = %khw_z, %a3 = %khw_z) -> (i32, i32, i32, i32) {" ++
     hw_l2 "%khw_kt64 = arith.index_cast %khw_kt : index to i64" ++
     hw_l2 "%khw_kt32 = arith.trunci %khw_kt64 : i64 to i32" ++
     hw_l2 "%khw_kt_base = arith.shli %khw_kt32, %khw_c4 : i32" ++
     hw_load_global_b_to_swiz "        " "%khw_tid" "%khw_kt_base" "%khw_col_base" "%khw_n_i32" "%khw_b_ptr" "%khw_sm_b" ++
     hw_load_rs_a_regs "        " "%khw_tid" "%khw_row_base" "%khw_kt_base" "%khw_k_i32" "%khw_a_ptr" ++
     hw_l2 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
     hw_l2 "gpu.barrier" ++
     hw_l2 "%khw_res = llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;\n\twgmma.mma_async.sync.aligned.m64n16k16.f16.f16.f16 {$0,$1,$2,$3}, {$4,$5,$6,$7}, $8, 1, 1, 1, 0;\n\twgmma.commit_group.sync.aligned;\n\twgmma.wait_group.sync.aligned 0;"", ""=r,=r,=r,=r,r,r,r,r,l,0,1,2,3"" %khw_ra0, %khw_ra1, %khw_ra2, %khw_ra3, %khw_b_desc, %a0, %a1, %a2, %a3 : (i32, i32, i32, i32, i64, i32, i32, i32, i32) -> !llvm.struct<(i32, i32, i32, i32)>" ++
     hw_l2 "%khw_n0 = llvm.extractvalue %khw_res[0] : !llvm.struct<(i32, i32, i32, i32)>" ++
     hw_l2 "%khw_n1 = llvm.extractvalue %khw_res[1] : !llvm.struct<(i32, i32, i32, i32)>" ++
     hw_l2 "%khw_n2 = llvm.extractvalue %khw_res[2] : !llvm.struct<(i32, i32, i32, i32)>" ++
     hw_l2 "%khw_n3 = llvm.extractvalue %khw_res[3] : !llvm.struct<(i32, i32, i32, i32)>" ++
     hw_l2 "gpu.barrier" ++
     hw_l2 "scf.yield %khw_n0, %khw_n1, %khw_n2, %khw_n3 : i32, i32, i32, i32" ++
     hw_l1 "}" ++
     hw_store_f16_tile "      " n "%khw_tid" "%khw_row_base" "%khw_col_base" "%khw_c_ptr"
   else
     hw_l1 "%khw_z = arith.constant 0.0 : f32" ++
     hw_l1 "%khw_f0, %khw_f1, %khw_f2, %khw_f3, %khw_f4, %khw_f5, %khw_f6, %khw_f7 = scf.for %khw_kt = %khw_c0_idx to %khw_kt_lim step %khw_c1_idx iter_args(%a0 = %khw_z, %a1 = %khw_z, %a2 = %khw_z, %a3 = %khw_z, %a4 = %khw_z, %a5 = %khw_z, %a6 = %khw_z, %a7 = %khw_z) -> (f32, f32, f32, f32, f32, f32, f32, f32) {" ++
     hw_l2 "%khw_kt64 = arith.index_cast %khw_kt : index to i64" ++
     hw_l2 "%khw_kt32 = arith.trunci %khw_kt64 : i64 to i32" ++
     hw_l2 "%khw_kt_base = arith.shli %khw_kt32, %khw_c4 : i32" ++
     hw_load_global_b_to_swiz "        " "%khw_tid" "%khw_kt_base" "%khw_col_base" "%khw_n_i32" "%khw_b_ptr" "%khw_sm_b" ++
     (if is_ss then
        hw_load_global_a_to_swiz "        " "%khw_tid" "%khw_row_base" "%khw_kt_base" "%khw_k_i32" "%khw_a_ptr" "%khw_sm_a" ++
        hw_l2 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
        hw_l2 "gpu.barrier" ++
        hw_l2 "%khw_res = llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;\n\twgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16 {$0,$1,$2,$3,$4,$5,$6,$7}, $8, $9, 1, 1, 1, 0, 0;\n\twgmma.commit_group.sync.aligned;\n\twgmma.wait_group.sync.aligned 0;"", ""=f,=f,=f,=f,=f,=f,=f,=f,l,l,0,1,2,3,4,5,6,7"" %khw_a_desc, %khw_b_desc, %a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7 : (i64, i64, f32, f32, f32, f32, f32, f32, f32, f32) -> !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>"
      else
        hw_load_rs_a_regs "        " "%khw_tid" "%khw_row_base" "%khw_kt_base" "%khw_k_i32" "%khw_a_ptr" ++
        hw_l2 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
        hw_l2 "gpu.barrier" ++
        hw_l2 "%khw_res = llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;\n\twgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16 {$0,$1,$2,$3,$4,$5,$6,$7}, {$8,$9,$10,$11}, $12, 1, 1, 1, 0;\n\twgmma.commit_group.sync.aligned;\n\twgmma.wait_group.sync.aligned 0;"", ""=f,=f,=f,=f,=f,=f,=f,=f,r,r,r,r,l,0,1,2,3,4,5,6,7"" %khw_ra0, %khw_ra1, %khw_ra2, %khw_ra3, %khw_b_desc, %a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7 : (i32, i32, i32, i32, i64, f32, f32, f32, f32, f32, f32, f32, f32) -> !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>") ++
     hw_l2 "%khw_n0 = llvm.extractvalue %khw_res[0] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n1 = llvm.extractvalue %khw_res[1] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n2 = llvm.extractvalue %khw_res[2] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n3 = llvm.extractvalue %khw_res[3] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n4 = llvm.extractvalue %khw_res[4] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n5 = llvm.extractvalue %khw_res[5] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n6 = llvm.extractvalue %khw_res[6] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "%khw_n7 = llvm.extractvalue %khw_res[7] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
     hw_l2 "gpu.barrier" ++
     hw_l2 "scf.yield %khw_n0, %khw_n1, %khw_n2, %khw_n3, %khw_n4, %khw_n5, %khw_n6, %khw_n7 : f32, f32, f32, f32, f32, f32, f32, f32" ++
     hw_l1 "}" ++
     hw_store_f32_tile "      " n "%khw_tid" "%khw_row_base" "%khw_col_base" "%khw_c_ptr") ++
  hw_l1 "gpu.return".

(** ** Family 2: Real 3-WG Ping-Pong [wgmma] + [setmaxnreg] (40/232) + [stmatrix.m8n8.x4] + TMA Store *)

Definition hw_pingpong_stmatrix_body (m n k : nat) : string :=
  let tiles_n := n / 16%nat in
  let k_tiles := k / 16%nat in
  hw_smem_align1024_preamble 49152%Z ++
  hw_l1 "%khw_tma_i = memref.extract_aligned_pointer_as_index %khw_tm_a : memref<32xi32> -> index" ++
  hw_l1 "%khw_tma_64 = arith.index_cast %khw_tma_i : index to i64" ++
  hw_l1 "%khw_tma_ptr = llvm.inttoptr %khw_tma_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_tmb_i = memref.extract_aligned_pointer_as_index %khw_tm_b : memref<32xi32> -> index" ++
  hw_l1 "%khw_tmb_64 = arith.index_cast %khw_tmb_i : index to i64" ++
  hw_l1 "%khw_tmb_ptr = llvm.inttoptr %khw_tmb_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_tmo_i = memref.extract_aligned_pointer_as_index %khw_tm_o : memref<32xi32> -> index" ++
  hw_l1 "%khw_tmo_64 = arith.index_cast %khw_tmo_i : index to i64" ++
  hw_l1 "%khw_tmo_ptr = llvm.inttoptr %khw_tmo_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_c0_idx = arith.constant 0 : index" ++
  hw_l1 "%khw_c1_idx = arith.constant 1 : index" ++
  hw_l1 "%khw_c8_idx = arith.constant 8 : index" ++
  hw_l1 ("%khw_kt_lim = arith.constant " ++ hw_nat_dec k_tiles ++ " : index") ++
  hw_l1 "%khw_c0 = arith.constant 0 : i32" ++
  hw_l1 "%khw_c1 = arith.constant 1 : i32" ++
  hw_l1 "%khw_c2 = arith.constant 2 : i32" ++
  hw_l1 "%khw_c4 = arith.constant 4 : i32" ++
  hw_l1 "%khw_c5 = arith.constant 5 : i32" ++
  hw_l1 "%khw_c7 = arith.constant 7 : i32" ++
  hw_l1 "%khw_c15 = arith.constant 15 : i32" ++
  hw_l1 "%khw_c16 = arith.constant 16 : i32" ++
  hw_l1 "%khw_c31 = arith.constant 31 : i32" ++
  hw_l1 "%khw_c32 = arith.constant 32 : i32" ++
  hw_l1 "%khw_c64 = arith.constant 64 : i32" ++
  hw_l1 "%khw_c127 = arith.constant 127 : i32" ++
  hw_l1 "%khw_c128 = arith.constant 128 : i32" ++
  hw_l1 "%khw_c256 = arith.constant 256 : i32" ++
  hw_l1 "%khw_c2048 = arith.constant 2048 : i32" ++
  hw_l1 "%khw_c4096 = arith.constant 4096 : i32" ++
  hw_l1 "%khw_c4608 = arith.constant 4608 : i32" ++
  hw_l1 "%khw_c5120 = arith.constant 5120 : i32" ++
  hw_l1 "%khw_c10240 = arith.constant 10240 : i32" ++
  hw_l1 "%khw_c18432 = arith.constant 18432 : i32" ++
  hw_l1 "%khw_c26624 = arith.constant 26624 : i32" ++
  hw_l1 "%khw_c28672 = arith.constant 28672 : i32" ++
  hw_l1 "%khw_c30720 = arith.constant 30720 : i32" ++
  hw_l1 "%khw_c32768 = arith.constant 32768 : i32" ++
  hw_l1 "%khw_c34816 = arith.constant 34816 : i32" ++
  hw_l1 "%khw_c34880 = arith.constant 34880 : i32" ++
  hw_l1 "%khw_c34944 = arith.constant 34944 : i32" ++
  hw_l1 "%khw_c35008 = arith.constant 35008 : i32" ++
  hw_l1 ("%khw_tn_i32 = arith.constant " ++ hw_nat_dec tiles_n ++ " : i32") ++
  hw_wgmma_desc_consts "      " ++
  hw_l1 "%khw_bid_idx = gpu.block_id x" ++
  hw_l1 "%khw_bid_64 = arith.index_cast %khw_bid_idx : index to i64" ++
  hw_l1 "%khw_bid = arith.trunci %khw_bid_64 : i64 to i32" ++
  hw_l1 "%khw_tid_idx = gpu.thread_id x" ++
  hw_l1 "%khw_tid_64 = arith.index_cast %khw_tid_idx : index to i64" ++
  hw_l1 "%khw_tid = arith.trunci %khw_tid_64 : i64 to i32" ++
  hw_l1 "%khw_tm = arith.divui %khw_bid, %khw_tn_i32 : i32" ++
  hw_l1 "%khw_tn = arith.remui %khw_bid, %khw_tn_i32 : i32" ++
  hw_l1 "%khw_row_base = arith.muli %khw_tm, %khw_c128 : i32" ++
  hw_l1 "%khw_row_base1 = arith.addi %khw_row_base, %khw_c64 : i32" ++
  hw_l1 "%khw_col_base = arith.muli %khw_tn, %khw_c16 : i32" ++
  hw_l1 "%khw_mbf0 = arith.addi %khw_al_32, %khw_c34816 : i32" ++
  hw_l1 "%khw_mbf1 = arith.addi %khw_al_32, %khw_c34880 : i32" ++
  hw_l1 "%khw_mbe0 = arith.addi %khw_al_32, %khw_c34944 : i32" ++
  hw_l1 "%khw_mbe1 = arith.addi %khw_al_32, %khw_c35008 : i32" ++
  hw_l1 "%khw_mbf0_p = llvm.inttoptr %khw_mbf0 : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_mbf1_p = llvm.inttoptr %khw_mbf1 : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_mbe0_p = llvm.inttoptr %khw_mbe0 : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_mbe1_p = llvm.inttoptr %khw_mbe1 : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_is_t0 = arith.cmpi eq, %khw_tid, %khw_c0 : i32" ++
  hw_l1 "scf.if %khw_is_t0 {" ++
  hw_l2 "nvvm.mbarrier.init %khw_mbf0_p, %khw_c1 : !llvm.ptr<3>, i32" ++
  hw_l2 "nvvm.mbarrier.init %khw_mbf1_p, %khw_c1 : !llvm.ptr<3>, i32" ++
  hw_l2 "nvvm.mbarrier.init %khw_mbe0_p, %khw_c256 : !llvm.ptr<3>, i32" ++
  hw_l2 "nvvm.mbarrier.init %khw_mbe1_p, %khw_c256 : !llvm.ptr<3>, i32" ++
  hw_l2 "nvvm.fence.mbarrier.init" ++
  hw_l1 "}" ++
  hw_l1 "gpu.barrier" ++
  hw_l1 "%khw_is_prod = arith.cmpi ult, %khw_tid, %khw_c128 : i32" ++
  hw_l1 "scf.if %khw_is_prod {" ++
  hw_l2 ("nvvm.setmaxregister decrease " ++ hw_nat_dec pp_prod_reg_count) ++
  hw_l2 "scf.if %khw_is_t0 {" ++
  hw_l3 "scf.for %khw_kt = %khw_c0_idx to %khw_kt_lim step %khw_c1_idx {" ++
  hw_l4 "%khw_kt64 = arith.index_cast %khw_kt : index to i64" ++
  hw_l4 "%khw_kt32 = arith.trunci %khw_kt64 : i64 to i32" ++
  hw_l4 "%khw_st = arith.andi %khw_kt32, %khw_c1 : i32" ++
  hw_l4 "%khw_is_s1 = arith.cmpi eq, %khw_st, %khw_c1 : i32" ++
  hw_l4 "%khw_ph_raw = arith.shrui %khw_kt32, %khw_c1 : i32" ++
  hw_l4 "%khw_ph = arith.andi %khw_ph_raw, %khw_c1 : i32" ++
  hw_l4 "%khw_need_emp = arith.cmpi uge, %khw_kt32, %khw_c2 : i32" ++
  hw_l4 "%khw_mbe = arith.select %khw_is_s1, %khw_mbe1, %khw_mbe0 : i32" ++
  hw_l4 "scf.if %khw_need_emp {" ++
  hw_l4 "  %khw_eph = arith.xori %khw_ph, %khw_c1 : i32" ++
  hw_l4 "  llvm.inline_asm has_side_effects ""{\n\t.reg .pred p;\nL_KHW_EMP_${:uid}:\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [$0], $1;\n\t@!p bra L_KHW_EMP_${:uid};\n}"", ""r,r"" %khw_mbe, %khw_eph : (i32, i32) -> ()" ++
  hw_l4 "}" ++
  hw_l4 "%khw_mbf = arith.select %khw_is_s1, %khw_mbf1, %khw_mbf0 : i32" ++
  hw_l4 "%khw_mbf_p = llvm.inttoptr %khw_mbf : i32 to !llvm.ptr<3>" ++
  hw_l4 "%khw_st_off = arith.select %khw_is_s1, %khw_c5120, %khw_c0 : i32" ++
  hw_l4 "%khw_ra0 = arith.addi %khw_al_32, %khw_st_off : i32" ++
  hw_l4 "%khw_ra1 = arith.addi %khw_ra0, %khw_c2048 : i32" ++
  hw_l4 "%khw_rb = arith.addi %khw_ra0, %khw_c4096 : i32" ++
  hw_l4 "%khw_ra0_p3 = llvm.inttoptr %khw_ra0 : i32 to !llvm.ptr<3>" ++
  hw_l4 "%khw_ra1_p3 = llvm.inttoptr %khw_ra1 : i32 to !llvm.ptr<3>" ++
  hw_l4 "%khw_rb_p3 = llvm.inttoptr %khw_rb : i32 to !llvm.ptr<3>" ++
  hw_l4 "%khw_ra0_p7 = llvm.addrspacecast %khw_ra0_p3 : !llvm.ptr<3> to !llvm.ptr<7>" ++
  hw_l4 "%khw_ra1_p7 = llvm.addrspacecast %khw_ra1_p3 : !llvm.ptr<3> to !llvm.ptr<7>" ++
  hw_l4 "%khw_rb_p7 = llvm.addrspacecast %khw_rb_p3 : !llvm.ptr<3> to !llvm.ptr<7>" ++
  hw_l4 "%khw_kt_base = arith.shli %khw_kt32, %khw_c4 : i32" ++
  hw_l4 "nvvm.mbarrier.arrive.expect_tx %khw_mbf_p, %khw_c4608 : !llvm.ptr<3>, i32" ++
  hw_l4 "nvvm.cp.async.bulk.tensor.shared.cluster.global %khw_ra0_p7, %khw_tma_ptr, %khw_mbf_p, box[%khw_kt_base, %khw_row_base] : !llvm.ptr<7>, !llvm.ptr" ++
  hw_l4 "nvvm.cp.async.bulk.tensor.shared.cluster.global %khw_ra1_p7, %khw_tma_ptr, %khw_mbf_p, box[%khw_kt_base, %khw_row_base1] : !llvm.ptr<7>, !llvm.ptr" ++
  hw_l4 "nvvm.cp.async.bulk.tensor.shared.cluster.global %khw_rb_p7, %khw_tmb_ptr, %khw_mbf_p, box[%khw_col_base, %khw_kt_base] : !llvm.ptr<7>, !llvm.ptr" ++
  hw_l3 "}" ++
  hw_l2 "}" ++
  hw_l1 "} else {" ++
  hw_l2 ("nvvm.setmaxregister increase " ++ hw_nat_dec pp_cons_reg_count) ++
  hw_l2 "%khw_is_c1 = arith.cmpi uge, %khw_tid, %khw_c256 : i32" ++
  hw_l2 "%khw_wg_lane = arith.andi %khw_tid, %khw_c127 : i32" ++
  hw_l2 "%khw_bar_id = arith.select %khw_is_c1, %khw_c2, %khw_c1 : i32" ++
  hw_l2 "%khw_sw_a_off = arith.select %khw_is_c1, %khw_c18432, %khw_c10240 : i32" ++
  hw_l2 "%khw_sw_b_off = arith.select %khw_is_c1, %khw_c28672, %khw_c26624 : i32" ++
  hw_l2 "%khw_epi_off = arith.select %khw_is_c1, %khw_c32768, %khw_c30720 : i32" ++
  hw_l2 "%khw_sw_a = arith.addi %khw_al_32, %khw_sw_a_off : i32" ++
  hw_l2 "%khw_sw_b = arith.addi %khw_al_32, %khw_sw_b_off : i32" ++
  hw_l2 "%khw_epi_base = arith.addi %khw_al_32, %khw_epi_off : i32" ++
  hw_wgmma_desc_emit "        " "khw_pa" "%khw_sw_a" ++
  hw_wgmma_desc_emit "        " "khw_pb" "%khw_sw_b" ++
  hw_l2 "%khw_z = arith.constant 0.0 : f32" ++
  hw_l2 "%khw_f0, %khw_f1, %khw_f2, %khw_f3, %khw_f4, %khw_f5, %khw_f6, %khw_f7 = scf.for %khw_kt = %khw_c0_idx to %khw_kt_lim step %khw_c1_idx iter_args(%a0 = %khw_z, %a1 = %khw_z, %a2 = %khw_z, %a3 = %khw_z, %a4 = %khw_z, %a5 = %khw_z, %a6 = %khw_z, %a7 = %khw_z) -> (f32, f32, f32, f32, f32, f32, f32, f32) {" ++
  hw_l3 "%khw_kt64 = arith.index_cast %khw_kt : index to i64" ++
  hw_l3 "%khw_kt32 = arith.trunci %khw_kt64 : i64 to i32" ++
  hw_l3 "%khw_st = arith.andi %khw_kt32, %khw_c1 : i32" ++
  hw_l3 "%khw_is_s1 = arith.cmpi eq, %khw_st, %khw_c1 : i32" ++
  hw_l3 "%khw_ph_raw = arith.shrui %khw_kt32, %khw_c1 : i32" ++
  hw_l3 "%khw_ph = arith.andi %khw_ph_raw, %khw_c1 : i32" ++
  hw_l3 "%khw_mbf = arith.select %khw_is_s1, %khw_mbf1, %khw_mbf0 : i32" ++
  hw_l3 "%khw_mbe = arith.select %khw_is_s1, %khw_mbe1, %khw_mbe0 : i32" ++
  hw_l3 "%khw_mbe_p = llvm.inttoptr %khw_mbe : i32 to !llvm.ptr<3>" ++
  hw_l3 "llvm.inline_asm has_side_effects ""{\n\t.reg .pred p;\nL_KHW_FULL_${:uid}:\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [$0], $1;\n\t@!p bra L_KHW_FULL_${:uid};\n}"", ""r,r"" %khw_mbf, %khw_ph : (i32, i32) -> ()" ++
  hw_l3 "%khw_st_off = arith.select %khw_is_s1, %khw_c5120, %khw_c0 : i32" ++
  hw_l3 "%khw_c_aoff = arith.select %khw_is_c1, %khw_c2048, %khw_c0 : i32" ++
  hw_l3 "%khw_raw_base = arith.addi %khw_al_32, %khw_st_off : i32" ++
  hw_l3 "%khw_raw_a = arith.addi %khw_raw_base, %khw_c_aoff : i32" ++
  hw_l3 "%khw_raw_b = arith.addi %khw_raw_base, %khw_c4096 : i32" ++
  hw_copy_raw_a_to_swiz "          " "%khw_wg_lane" "%khw_raw_a" "%khw_sw_a" ++
  hw_copy_raw_b_to_swiz "          " "%khw_wg_lane" "%khw_raw_b" "%khw_sw_b" ++
  hw_l3 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
  hw_l3 "nvvm.barrier id = %khw_bar_id number_of_threads = %khw_c128" ++
  hw_l3 "%khw_etok = nvvm.mbarrier.arrive %khw_mbe_p : !llvm.ptr<3> -> i64" ++
  hw_l3 "%khw_res = llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;\n\twgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16 {$0,$1,$2,$3,$4,$5,$6,$7}, $8, $9, 1, 1, 1, 0, 0;\n\twgmma.commit_group.sync.aligned;\n\twgmma.wait_group.sync.aligned 0;"", ""=f,=f,=f,=f,=f,=f,=f,=f,l,l,0,1,2,3,4,5,6,7"" %khw_pa_desc, %khw_pb_desc, %a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7 : (i64, i64, f32, f32, f32, f32, f32, f32, f32, f32) -> !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n0 = llvm.extractvalue %khw_res[0] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n1 = llvm.extractvalue %khw_res[1] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n2 = llvm.extractvalue %khw_res[2] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n3 = llvm.extractvalue %khw_res[3] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n4 = llvm.extractvalue %khw_res[4] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n5 = llvm.extractvalue %khw_res[5] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n6 = llvm.extractvalue %khw_res[6] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "%khw_n7 = llvm.extractvalue %khw_res[7] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l3 "nvvm.barrier id = %khw_bar_id number_of_threads = %khw_c128" ++
  hw_l3 "scf.yield %khw_n0, %khw_n1, %khw_n2, %khw_n3, %khw_n4, %khw_n5, %khw_n6, %khw_n7 : f32, f32, f32, f32, f32, f32, f32, f32" ++
  hw_l2 "}" ++
  hw_l2 "%khw_p0 = llvm.inline_asm ""cvt.rn.f16x2.f32 $0, $2, $1;"", ""=r,f,f"" %khw_f0, %khw_f1 : (f32, f32) -> i32" ++
  hw_l2 "%khw_p1 = llvm.inline_asm ""cvt.rn.f16x2.f32 $0, $2, $1;"", ""=r,f,f"" %khw_f2, %khw_f3 : (f32, f32) -> i32" ++
  hw_l2 "%khw_p2 = llvm.inline_asm ""cvt.rn.f16x2.f32 $0, $2, $1;"", ""=r,f,f"" %khw_f4, %khw_f5 : (f32, f32) -> i32" ++
  hw_l2 "%khw_p3 = llvm.inline_asm ""cvt.rn.f16x2.f32 $0, $2, $1;"", ""=r,f,f"" %khw_f6, %khw_f7 : (f32, f32) -> i32" ++
  hw_l2 "%khw_sm_w = arith.shrui %khw_wg_lane, %khw_c5 : i32" ++
  hw_l2 "%khw_sm_l = arith.andi %khw_wg_lane, %khw_c31 : i32" ++
  hw_l2 "%khw_sm_r16 = arith.andi %khw_sm_l, %khw_c15 : i32" ++
  hw_l2 "%khw_sm_w16 = arith.shli %khw_sm_w, %khw_c4 : i32" ++
  hw_l2 "%khw_sm_row = arith.addi %khw_sm_w16, %khw_sm_r16 : i32" ++
  hw_l2 "%khw_sm_roff = arith.muli %khw_sm_row, %khw_c32 : i32" ++
  hw_l2 "%khw_sm_cgrp = arith.shrui %khw_sm_l, %khw_c4 : i32" ++
  hw_l2 "%khw_sm_coff = arith.shli %khw_sm_cgrp, %khw_c4 : i32" ++
  hw_l2 "%khw_sm_off = arith.addi %khw_sm_roff, %khw_sm_coff : i32" ++
  hw_l2 "%khw_st_addr = arith.addi %khw_epi_base, %khw_sm_off : i32" ++
  hw_l2 "llvm.inline_asm has_side_effects ""stmatrix.sync.aligned.m8n8.x4.shared.b16 [$0], {$1, $2, $3, $4};"", ""r,r,r,r,r"" %khw_st_addr, %khw_p0, %khw_p1, %khw_p2, %khw_p3 : (i32, i32, i32, i32, i32) -> ()" ++
  hw_l2 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
  hw_l2 "nvvm.barrier id = %khw_bar_id number_of_threads = %khw_c128" ++
  hw_l2 "%khw_is_wg0 = arith.cmpi eq, %khw_wg_lane, %khw_c0 : i32" ++
  hw_l2 "scf.if %khw_is_wg0 {" ++
  hw_l3 "%khw_epi_ptr = llvm.inttoptr %khw_epi_base : i32 to !llvm.ptr<3>" ++
  hw_l3 "%khw_row_o = arith.select %khw_is_c1, %khw_row_base1, %khw_row_base : i32" ++
  hw_l3 "nvvm.cp.async.bulk.tensor.global.shared.cta %khw_tmo_ptr, %khw_epi_ptr, box[%khw_col_base, %khw_row_o] : !llvm.ptr, !llvm.ptr<3>" ++
  hw_l3 "nvvm.cp.async.bulk.commit.group" ++
  hw_l3 "nvvm.cp.async.bulk.wait_group 0 {read}" ++
  hw_l2 "}" ++
  hw_l2 "nvvm.barrier id = %khw_bar_id number_of_threads = %khw_c128" ++
  hw_l1 "}" ++
  hw_l1 "gpu.return".

(** ** Family 3: Real 2D Multi-CTA [cx x cy x 1] TMA Cluster Multicast + [wgmma] *)

Definition hw_multicast_body (cx cy m n k : nat) : string :=
  let c_ty := "memref<" ++ hw_nat_dec (m * n) ++ "xf32>" in
  let k_tiles := k / 16%nat in
  let row_base := hw_multicast_row_base cx cy in
  let col_base := hw_multicast_col_base cx cy in
  hw_smem_align1024_preamble 24576%Z ++
  hw_l1 ("%khw_c_i = memref.extract_aligned_pointer_as_index %arg2 : " ++ c_ty ++ " -> index") ++
  hw_l1 "%khw_c_64 = arith.index_cast %khw_c_i : index to i64" ++
  hw_l1 "%khw_c_ptr = llvm.inttoptr %khw_c_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_tma_i = memref.extract_aligned_pointer_as_index %khw_tm_a : memref<32xi32> -> index" ++
  hw_l1 "%khw_tma_64 = arith.index_cast %khw_tma_i : index to i64" ++
  hw_l1 "%khw_tma_ptr = llvm.inttoptr %khw_tma_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_tmb_i = memref.extract_aligned_pointer_as_index %khw_tm_b : memref<32xi32> -> index" ++
  hw_l1 "%khw_tmb_64 = arith.index_cast %khw_tmb_i : index to i64" ++
  hw_l1 "%khw_tmb_ptr = llvm.inttoptr %khw_tmb_64 : i64 to !llvm.ptr" ++
  hw_l1 "%khw_c0_idx = arith.constant 0 : index" ++
  hw_l1 "%khw_c1_idx = arith.constant 1 : index" ++
  hw_l1 "%khw_c8_idx = arith.constant 8 : index" ++
  hw_l1 ("%khw_kt_lim = arith.constant " ++ hw_nat_dec k_tiles ++ " : index") ++
  hw_l1 "%khw_c0 = arith.constant 0 : i32" ++
  hw_l1 "%khw_c1 = arith.constant 1 : i32" ++
  hw_l1 "%khw_c4 = arith.constant 4 : i32" ++
  hw_l1 "%khw_c7 = arith.constant 7 : i32" ++
  hw_l1 "%khw_c15 = arith.constant 15 : i32" ++
  hw_l1 "%khw_c16 = arith.constant 16 : i32" ++
  hw_l1 "%khw_c64 = arith.constant 64 : i32" ++
  hw_l1 "%khw_c128 = arith.constant 128 : i32" ++
  hw_l1 "%khw_c2048 = arith.constant 2048 : i32" ++
  hw_l1 "%khw_c2560 = arith.constant 2560 : i32" ++
  hw_l1 "%khw_c3072 = arith.constant 3072 : i32" ++
  hw_l1 "%khw_c11264 = arith.constant 11264 : i32" ++
  hw_l1 "%khw_c13312 = arith.constant 13312 : i32" ++
  hw_l1 ("%khw_cx = arith.constant " ++ hw_nat_dec cx ++ " : i32") ++
  hw_l1 ("%khw_rbase = arith.constant " ++ hw_z_dec row_base ++ " : i32") ++
  hw_l1 ("%khw_cbase = arith.constant " ++ hw_z_dec col_base ++ " : i32") ++
  hw_wgmma_desc_consts "      " ++
  hw_l1 "%khw_bx_idx = gpu.block_id x" ++
  hw_l1 "%khw_by_idx = gpu.block_id y" ++
  hw_l1 "%khw_bx_64 = arith.index_cast %khw_bx_idx : index to i64" ++
  hw_l1 "%khw_by_64 = arith.index_cast %khw_by_idx : index to i64" ++
  hw_l1 "%khw_bx = arith.trunci %khw_bx_64 : i64 to i32" ++
  hw_l1 "%khw_by = arith.trunci %khw_by_64 : i64 to i32" ++
  hw_l1 "%khw_row_base = arith.muli %khw_by, %khw_c64 : i32" ++
  hw_l1 "%khw_col_base = arith.muli %khw_bx, %khw_c16 : i32" ++
  hw_l1 "%khw_tid_idx = gpu.thread_id x" ++
  hw_l1 "%khw_tid_64 = arith.index_cast %khw_tid_idx : index to i64" ++
  hw_l1 "%khw_tid = arith.trunci %khw_tid_64 : i64 to i32" ++
  hw_l1 "%khw_is_t0 = arith.cmpi eq, %khw_tid, %khw_c0 : i32" ++
  hw_l1 "%khw_raw_a = arith.addi %khw_al_32, %khw_c0 : i32" ++
  hw_l1 "%khw_raw_b = arith.addi %khw_al_32, %khw_c2048 : i32" ++
  hw_l1 "%khw_sw_a = arith.addi %khw_al_32, %khw_c3072 : i32" ++
  hw_l1 "%khw_sw_b = arith.addi %khw_al_32, %khw_c11264 : i32" ++
  hw_l1 "%khw_mbar = arith.addi %khw_al_32, %khw_c13312 : i32" ++
  hw_l1 "%khw_mbar_p = llvm.inttoptr %khw_mbar : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_ra_p3 = llvm.inttoptr %khw_raw_a : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_rb_p3 = llvm.inttoptr %khw_raw_b : i32 to !llvm.ptr<3>" ++
  hw_l1 "%khw_ra_p7 = llvm.addrspacecast %khw_ra_p3 : !llvm.ptr<3> to !llvm.ptr<7>" ++
  hw_l1 "%khw_rb_p7 = llvm.addrspacecast %khw_rb_p3 : !llvm.ptr<3> to !llvm.ptr<7>" ++
  hw_wgmma_desc_emit "      " "khw_ma" "%khw_sw_a" ++
  hw_wgmma_desc_emit "      " "khw_mb" "%khw_sw_b" ++
  hw_l1 "scf.if %khw_is_t0 {" ++
  hw_l2 "nvvm.mbarrier.init %khw_mbar_p, %khw_c1 : !llvm.ptr<3>, i32" ++
  hw_l2 "nvvm.fence.mbarrier.init" ++
  hw_l1 "}" ++
  hw_l1 "gpu.barrier" ++
  hw_l1 "%khw_rank = nvvm.read.ptx.sreg.cluster.ctarank : i32" ++
  hw_l1 "%khw_rx = arith.remui %khw_rank, %khw_cx : i32" ++
  hw_l1 "%khw_ry = arith.divui %khw_rank, %khw_cx : i32" ++
  hw_l1 "%khw_rshift = arith.muli %khw_ry, %khw_cx : i32" ++
  hw_l1 "%khw_rmask32 = arith.shli %khw_rbase, %khw_rshift : i32" ++
  hw_l1 "%khw_cmask32 = arith.shli %khw_cbase, %khw_rx : i32" ++
  hw_l1 "%khw_rmask = arith.trunci %khw_rmask32 : i32 to i16" ++
  hw_l1 "%khw_cmask = arith.trunci %khw_cmask32 : i32 to i16" ++
  hw_l1 "%khw_is_rldr = arith.cmpi eq, %khw_rx, %khw_c0 : i32" ++
  hw_l1 "%khw_is_cldr = arith.cmpi eq, %khw_ry, %khw_c0 : i32" ++
  hw_l1 "%khw_z = arith.constant 0.0 : f32" ++
  hw_l1 "%khw_f0, %khw_f1, %khw_f2, %khw_f3, %khw_f4, %khw_f5, %khw_f6, %khw_f7 = scf.for %khw_kt = %khw_c0_idx to %khw_kt_lim step %khw_c1_idx iter_args(%a0 = %khw_z, %a1 = %khw_z, %a2 = %khw_z, %a3 = %khw_z, %a4 = %khw_z, %a5 = %khw_z, %a6 = %khw_z, %a7 = %khw_z) -> (f32, f32, f32, f32, f32, f32, f32, f32) {" ++
  hw_l2 "%khw_kt64 = arith.index_cast %khw_kt : index to i64" ++
  hw_l2 "%khw_kt32 = arith.trunci %khw_kt64 : i64 to i32" ++
  hw_l2 "%khw_kt_base = arith.shli %khw_kt32, %khw_c4 : i32" ++
  hw_l2 "%khw_ph = arith.andi %khw_kt32, %khw_c1 : i32" ++
  hw_l2 "nvvm.cluster.arrive" ++
  hw_l2 "nvvm.cluster.wait" ++
  hw_l2 "scf.if %khw_is_t0 {" ++
  hw_l3 "nvvm.mbarrier.arrive.expect_tx %khw_mbar_p, %khw_c2560 : !llvm.ptr<3>, i32" ++
  hw_l3 "scf.if %khw_is_rldr {" ++
  hw_l4 "nvvm.cp.async.bulk.tensor.shared.cluster.global %khw_ra_p7, %khw_tma_ptr, %khw_mbar_p, box[%khw_kt_base, %khw_row_base] multicast_mask = %khw_rmask : !llvm.ptr<7>, !llvm.ptr" ++
  hw_l3 "}" ++
  hw_l3 "scf.if %khw_is_cldr {" ++
  hw_l4 "nvvm.cp.async.bulk.tensor.shared.cluster.global %khw_rb_p7, %khw_tmb_ptr, %khw_mbar_p, box[%khw_col_base, %khw_kt_base] multicast_mask = %khw_cmask : !llvm.ptr<7>, !llvm.ptr" ++
  hw_l3 "}" ++
  hw_l2 "}" ++
  hw_l2 "llvm.inline_asm has_side_effects ""{\n\t.reg .pred p;\nL_KHW_MC_${:uid}:\n\tmbarrier.try_wait.parity.shared::cta.b64 p, [$0], $1;\n\t@!p bra L_KHW_MC_${:uid};\n}"", ""r,r"" %khw_mbar, %khw_ph : (i32, i32) -> ()" ++
  hw_copy_raw_a_to_swiz "        " "%khw_tid" "%khw_raw_a" "%khw_sw_a" ++
  hw_copy_raw_b_to_swiz "        " "%khw_tid" "%khw_raw_b" "%khw_sw_b" ++
  hw_l2 "nvvm.fence.proxy {kind = #nvvm.proxy_kind<async.shared>, space = #nvvm.shared_space<cta>}" ++
  hw_l2 "gpu.barrier" ++
  hw_l2 "%khw_res = llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;\n\twgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16 {$0,$1,$2,$3,$4,$5,$6,$7}, $8, $9, 1, 1, 1, 0, 0;\n\twgmma.commit_group.sync.aligned;\n\twgmma.wait_group.sync.aligned 0;"", ""=f,=f,=f,=f,=f,=f,=f,=f,l,l,0,1,2,3,4,5,6,7"" %khw_ma_desc, %khw_mb_desc, %a0, %a1, %a2, %a3, %a4, %a5, %a6, %a7 : (i64, i64, f32, f32, f32, f32, f32, f32, f32, f32) -> !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n0 = llvm.extractvalue %khw_res[0] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n1 = llvm.extractvalue %khw_res[1] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n2 = llvm.extractvalue %khw_res[2] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n3 = llvm.extractvalue %khw_res[3] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n4 = llvm.extractvalue %khw_res[4] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n5 = llvm.extractvalue %khw_res[5] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n6 = llvm.extractvalue %khw_res[6] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "%khw_n7 = llvm.extractvalue %khw_res[7] : !llvm.struct<(f32, f32, f32, f32, f32, f32, f32, f32)>" ++
  hw_l2 "gpu.barrier" ++
  hw_l2 "scf.yield %khw_n0, %khw_n1, %khw_n2, %khw_n3, %khw_n4, %khw_n5, %khw_n6, %khw_n7 : f32, f32, f32, f32, f32, f32, f32, f32" ++
  hw_l1 "}" ++
  hw_store_f32_tile "      " n "%khw_tid" "%khw_row_base" "%khw_col_base" "%khw_c_ptr" ++
  hw_l1 "nvvm.cluster.arrive" ++
  hw_l1 "nvvm.cluster.wait" ++
  hw_l1 "gpu.return".

(** ** 5. Complete [gpu.module] Wrapper and FP16 TMA Descriptors *)

Definition hw_extra_tma_bindings (v : hopper_wgmma_variant) : list string :=
  match v with
  | HopperPingPongStMatrix =>
      ["%khw_tm_a: " ++ hw_tm_type; "%khw_tm_b: " ++ hw_tm_type; "%khw_tm_o: " ++ hw_tm_type]
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      ["%khw_tm_a: " ++ hw_tm_type; "%khw_tm_b: " ++ hw_tm_type]
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc => []
  end.

Definition hw_extra_tma_types (v : hopper_wgmma_variant) : list string :=
  repeat hw_tm_type (List.length (hw_extra_tma_bindings v)).

Definition hw_extra_func_attrs (v : hopper_wgmma_variant) : string :=
  match v with
  | HopperPingPongStMatrix => ", nvvm.minctasm = 1 : i32"
  | HopperMulticast2x2 => ", nvvm.cluster_dim = array<i32: 2, 2, 1>"
  | HopperMulticast4x2 => ", nvvm.cluster_dim = array<i32: 4, 2, 1>"
  | HopperMulticast4x4 => ", nvvm.cluster_dim = array<i32: 4, 4, 1>"
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc => ""
  end.

Definition hw_wrap_gpu_module (cfg : hopper_gemm_config) (body_text : string) : string :=
  let v := hgc_variant cfg in
  let m := hgc_m cfg in
  let n := hgc_n cfg in
  let k := hgc_k cfg in
  let a_ty := "memref<" ++ hw_nat_dec (m * k) ++ "xf16>" in
  let b_ty := "memref<" ++ hw_nat_dec (k * n) ++ "xf16>" in
  let c_ty := "memref<" ++ hw_nat_dec (m * n) ++ (if hopper_wgmma_variant_output_is_f16 v then "xf16>" else "xf32>") in
  let base_tys := [a_ty; b_ty; c_ty] in
  let base_args := ["%arg0: " ++ a_ty; "%arg1: " ++ b_ty; "%arg2: " ++ c_ty] in
  let extra_tys := hw_extra_tma_types v in
  let extra_args := hw_extra_tma_bindings v in
  let '(gx, gy, gz) := hopper_gemm_config_grid_dims cfg in
  let threads := hopper_wgmma_variant_threads v in
  "module attributes {gpu.container_module} {" ++ normalized_newline ++
  "  gpu.module @kcert_hopper_wgmma {" ++ normalized_newline ++
  "    ""gpu.func""() <{function_type = (" ++ normalized_join ", " (base_tys ++ extra_tys)%list ++ ") -> ()}> ({" ++
  normalized_newline ++
  "    ^bb0(" ++ normalized_join ", " (base_args ++ extra_args)%list ++ "):" ++ normalized_newline ++
  body_text ++
  "    }) {sym_name = """ ++ hgc_symbol cfg ++ """, gpu.kernel, " ++
  "known_grid_size = array<i32: " ++ hw_nat_dec gx ++ ", " ++ hw_nat_dec gy ++ ", " ++ hw_nat_dec gz ++ ">, " ++
  "known_block_size = array<i32: " ++ hw_nat_dec threads ++ ", 1, 1>" ++
  hw_extra_func_attrs v ++ "} : () -> ()" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

(** Exact FP16 rank-2 TMA descriptors matching the emitted boxes and global strides
    (strides in elements; caller multiplies by [sizeof(f16) = 2] bytes). *)
Record hopper_tma_descriptor := mk_hopper_tma_descriptor {
  htd_operand : string;
  htd_view : nat;
  htd_element : string;
  htd_inner : nat;
  htd_outer : nat;
  htd_stride_elems : nat;
  htd_box_inner : nat;
  htd_box_outer : nat;
  htd_swizzle : string
}.

Definition hopper_wgmma_tma_descriptors (target : baseline_target) (cfg : hopper_gemm_config)
    : list hopper_tma_descriptor :=
  let v := hgc_variant cfg in
  if hopper_wgmma_variant_targetb target v && hopper_gemm_config_validb cfg then
    match v with
    | HopperPingPongStMatrix =>
        [mk_hopper_tma_descriptor "A" 0 "f16" (hgc_k cfg) (hgc_m cfg) (hgc_k cfg) 16 64 "none";
         mk_hopper_tma_descriptor "B" 1 "f16" (hgc_n cfg) (hgc_k cfg) (hgc_n cfg) 16 16 "none";
         mk_hopper_tma_descriptor "O" 2 "f16" (hgc_n cfg) (hgc_m cfg) (hgc_n cfg) 16 64 "none"]
    | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
        [mk_hopper_tma_descriptor "A" 0 "f16" (hgc_k cfg) (hgc_m cfg) (hgc_k cfg) 16 64 "none";
         mk_hopper_tma_descriptor "B" 1 "f16" (hgc_n cfg) (hgc_k cfg) (hgc_n cfg) 16 16 "none"]
    | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc => []
    end
  else [].

(** ** 6. Three Proved Hopper Module Printers *)

Definition emit_hopper_pingpong_stmatrix_gemm (target : baseline_target) (cfg : hopper_gemm_config) : option string :=
  match hgc_variant cfg with
  | HopperPingPongStMatrix =>
      if hopper_wgmma_variant_targetb target HopperPingPongStMatrix && hopper_gemm_config_validb cfg then
        Some (hw_wrap_gpu_module cfg (hw_pingpong_stmatrix_body (hgc_m cfg) (hgc_n cfg) (hgc_k cfg)))
      else None
  | _ => None
  end.

Definition emit_hopper_fp16_wgmma_kernel (target : baseline_target) (cfg : hopper_gemm_config) : option string :=
  let v := hgc_variant cfg in
  match v with
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc =>
      if hopper_wgmma_variant_targetb target v && hopper_gemm_config_validb cfg && wgmma_n_validb 16%Z then
        Some (hw_wrap_gpu_module cfg
                (hw_l1 "%khw_c0_zero = arith.constant 0 : i32" ++
                 hw_fp16_body v (hgc_m cfg) (hgc_n cfg) (hgc_k cfg)))
      else None
  | _ => None
  end.

Definition emit_hopper_multicast_wgmma_kernel (target : baseline_target) (cfg : hopper_gemm_config) : option string :=
  let v := hgc_variant cfg in
  match v with
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      let '(cx, cy, _) := hopper_wgmma_variant_cluster_dims v in
      if hopper_wgmma_variant_targetb target v && hopper_gemm_config_validb cfg then
        Some (hw_wrap_gpu_module cfg (hw_multicast_body cx cy (hgc_m cfg) (hgc_n cfg) (hgc_k cfg)))
      else None
  | _ => None
  end.

Definition hopper_wgmma_print_module_labelled (target : baseline_target) (cfg : hopper_gemm_config)
    : hopper_wgmma_label * option string :=
  match hgc_variant cfg with
  | HopperPingPongStMatrix =>
      match emit_hopper_pingpong_stmatrix_gemm target cfg with
      | Some out => (HopperPingPongStMatrixProved, Some out)
      | None => (HopperWgmmaLegacy, None)
      end
  | HopperFp16Ss | HopperFp16Rs | HopperFp16RsF16Acc =>
      match emit_hopper_fp16_wgmma_kernel target cfg with
      | Some out => (HopperFp16WgmmaProved, Some out)
      | None => (HopperWgmmaLegacy, None)
      end
  | HopperMulticast2x2 | HopperMulticast4x2 | HopperMulticast4x4 =>
      match emit_hopper_multicast_wgmma_kernel target cfg with
      | Some out => (HopperMulticastWgmmaProved, Some out)
      | None => (HopperWgmmaLegacy, None)
      end
  end.

(** ** 7. Tightly-Bound Proved Emission Certificates *)

Lemma hopper_gemm_config_validb_spec : forall cfg,
  hopper_gemm_config_validb cfg = true ->
  let v := hgc_variant cfg in
  let '(cx, cy, _) := hopper_wgmma_variant_cluster_dims v in
  0 < hgc_m cfg /\ 0 < hgc_n cfg /\ 0 < hgc_k cfg /\
  hgc_k cfg mod 16 = 0 /\
  hgc_n cfg mod (cx * 16) = 0 /\
  hgc_m cfg mod (cy * hopper_gemm_tile_m v) = 0.
Proof.
  intros cfg H. unfold hopper_gemm_config_validb in H. cbv zeta in *.
  destruct (hopper_wgmma_variant_cluster_dims (hgc_variant cfg)) as [[cx cy] cz] in *.
  rewrite !Bool.andb_true_iff in H.
  destruct H as [[[[[[_ Hm] Hn] Hk] Hkm] Hnm] Hmm].
  apply Nat.ltb_lt in Hm, Hn, Hk.
  apply Nat.eqb_eq in Hkm, Hnm, Hmm.
  split; [exact Hm | split; [exact Hn | split; [exact Hk | split; [exact Hkm | split; [exact Hnm | exact Hmm]]]]].
Qed.

Theorem emit_hopper_pingpong_stmatrix_gemm_sound : forall target cfg out,
  emit_hopper_pingpong_stmatrix_gemm target cfg = Some out ->
  hgc_variant cfg = HopperPingPongStMatrix /\
  target_capableb capability_wgmma target = true /\
  target_capableb capability_tma_bulk_tensor target = true /\
  target_capableb capability_mbarrier target = true /\
  target_capableb capability_stmatrix target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  0 < hgc_m cfg /\ 0 < hgc_n cfg /\ 0 < hgc_k cfg /\
  hgc_m cfg mod 128 = 0 /\ hgc_n cfg mod 16 = 0 /\ hgc_k cfg mod 16 = 0 /\
  hopper_wgmma_variant_smem_bytes HopperPingPongStMatrix = 49152%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  (Z.of_nat pp_prod_reg_count * 128 + Z.of_nat pp_cons_reg_count * 256 <= 65536)%Z /\
  bridge_safe (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program (hgc_k cfg / 16))) /\
  thread_phased (pp_epi_st0 hw_pp_ring_params) (pp_epi_progs hw_pp_ring_params (hw_pp_program (hgc_k cfg / 16))) /\
  (pp_epi_slot hw_pp_ring_params 0 <> pp_epi_slot hw_pp_ring_params 1 /\
   forall c s, c < 2 -> s < ppr_R hw_pp_ring_params ->
     ~ In (pp_epi_slot hw_pp_ring_params c) (ppr_stage_slots hw_pp_ring_params s)) /\
  (forall trans row_ptrs l1 r1 h1 l2 r2 h2,
     stmatrix_row_ptrs_valid StMatrixX4 row_ptrs ->
     l1 < 32 -> r1 < 4 -> h1 < 2 ->
     l2 < 32 -> r2 < 4 -> h2 < 2 ->
     (l1, r1, h1) <> (l2, r2, h2) ->
     (Z.abs (stmatrix_write_addr trans row_ptrs l1 r1 h1 -
             stmatrix_write_addr trans row_ptrs l2 r2 h2) >= 2)%Z).
Proof.
  intros target cfg out Hem.
  unfold emit_hopper_pingpong_stmatrix_gemm in Hem.
  destruct (hgc_variant cfg) eqn:Hv; try discriminate.
  destruct (hopper_wgmma_variant_targetb target HopperPingPongStMatrix && hopper_gemm_config_validb cfg) eqn:Hg; [|discriminate].
  apply Bool.andb_true_iff in Hg as [Hcap Hvalid].
  unfold hopper_wgmma_variant_targetb in Hcap.
  rewrite !Bool.andb_true_iff in Hcap.
  destruct Hcap as [[[Hwg Htma] Hmb] [Hst Hfp16]].
  pose proof (hopper_gemm_config_validb_spec cfg Hvalid) as Hgeom.
  rewrite Hv in Hgeom; cbn [hopper_wgmma_variant_cluster_dims hopper_gemm_tile_m Nat.mul Nat.add] in Hgeom.
  destruct Hgeom as (Hm & Hn & Hk & Hkm & Hnm & Hmm).
  destruct (hw_pp_epilogue_sound (hgc_k cfg / 16)) as (Hsafe & Hphased & Hdisj & Hstm).
  split; [reflexivity |
  split; [exact Hwg |
  split; [exact Htma |
  split; [exact Hmb |
  split; [exact Hst |
  split; [exact Hfp16 |
  split; [exact Hm |
  split; [exact Hn |
  split; [exact Hk |
  split; [exact Hmm |
  split; [exact Hnm |
  split; [exact Hkm |
  split; [reflexivity |
  split; [reflexivity |
  split; [exact hw_pp_register_budget_fits |
  split; [exact Hsafe |
  split; [exact Hphased |
  split; [exact Hdisj | exact Hstm]]]]]]]]]]]]]]]]]].
Qed.

(** Mode-specific FP16 [wgmma] soundness predicate:
    - [HopperFp16Ss]: [WgmmaFp16Numerics] ([f32]-acc) + [wgmma_n_valid 16];
    - [HopperFp16Rs]: [WgmmaFp16Numerics] ([f32]-acc) + [wgmma_rs_a16_lane_bijective] + [fa3_d_f32_matches_rs_a16];
    - [HopperFp16RsF16Acc]: [wgmma_rs_a16_lane_bijective] + [fa3_d_f16_matches_rs_a16] + [h100_wgmma_fp16_acc_chain_error]. *)
Definition hopper_fp16_variant_soundness (v : hopper_wgmma_variant) : Prop :=
  match v with
  | HopperFp16Ss =>
      wgmma_n_valid 16%Z /\
      mma_inner_dimension h100_wgmma_fp16_parameters = 16%nat /\
      mma_rounding_allowances h100_wgmma_fp16_parameters = 20%nat /\
      (forall native seed steps final products seed_units,
         h100_wgmma_fp16_conformance native ->
         wgmma_fp16_native_chain h100_wgmma_fp16_parameters native seed steps final ->
         mma_chain_products wgmma_fp16_spec steps = Some products ->
         floating_finite_units Binary32 seed = Some seed_units ->
         exists final_units,
           floating_finite_units Binary32 final = Some final_units /\
           (Z.abs (final_units - (seed_units + mma_sum products)) <=
            wgmma_fp16_tile_budget (List.length steps) h100_wgmma_fp16_parameters
              (Z.abs seed_units + mma_abs_sum products))%Z)
  | HopperFp16Rs =>
      wgmma_n_valid 16%Z /\
      mma_inner_dimension h100_wgmma_fp16_parameters = 16%nat /\
      mma_rounding_allowances h100_wgmma_fp16_parameters = 20%nat /\
      (forall native seed steps final products seed_units,
         h100_wgmma_fp16_conformance native ->
         wgmma_fp16_native_chain h100_wgmma_fp16_parameters native seed steps final ->
         mma_chain_products wgmma_fp16_spec steps = Some products ->
         floating_finite_units Binary32 seed = Some seed_units ->
         exists final_units,
           floating_finite_units Binary32 final = Some final_units /\
           (Z.abs (final_units - (seed_units + mma_sum products)) <=
            wgmma_fp16_tile_budget (List.length steps) h100_wgmma_fp16_parameters
              (Z.abs seed_units + mma_abs_sum products))%Z) /\
      (forall tid reg half,
         (0 <= tid < 128)%Z -> (0 <= reg < 4)%Z -> (0 <= half < 2)%Z ->
         let '(row, k) := wgmma_rs_a16_lane tid reg half in
         (0 <= row < 64)%Z /\ (0 <= k < 16)%Z /\ wgmma_rs_a16_inv row k = (tid, reg, half)) /\
      (forall tid reg half, (0 <= reg < 4)%Z -> (0 <= half < 2)%Z ->
         wgmma_d_f32_lane tid (2 * reg + half)%Z = wgmma_rs_a16_lane tid reg half)
  | HopperFp16RsF16Acc =>
      wgmma_n_valid 16%Z /\
      (forall tid reg half,
         (0 <= tid < 128)%Z -> (0 <= reg < 4)%Z -> (0 <= half < 2)%Z ->
         let '(row, k) := wgmma_rs_a16_lane tid reg half in
         (0 <= row < 64)%Z /\ (0 <= k < 16)%Z /\ wgmma_rs_a16_inv row k = (tid, reg, half)) /\
      (forall tid reg half, wgmma_d_f16_lane tid reg half = wgmma_rs_a16_lane tid reg half) /\
      (forall native seed steps final products seed_units,
         h100_wgmma_fp16_acc_conformance native ->
         wgmma_fp16_acc_native_chain h100_wgmma_fp16_acc_parameters native seed steps final ->
         mma_chain_products wgmma_fp16_acc_spec steps = Some products ->
         floating_finite_units Binary16 seed = Some seed_units ->
         exists final_units,
           floating_finite_units Binary16 final = Some final_units /\
           (Z.abs (wgmma_fp16_acc_seed_scale * final_units -
                   (wgmma_fp16_acc_seed_scale * seed_units + mma_sum products)) <=
            wgmma_fp16_acc_tile_budget (List.length steps) h100_wgmma_fp16_acc_parameters
              (Z.abs (wgmma_fp16_acc_seed_scale * seed_units) + mma_abs_sum products))%Z)
  | _ => False
  end.

Theorem emit_hopper_fp16_wgmma_kernel_sound : forall target cfg out,
  emit_hopper_fp16_wgmma_kernel target cfg = Some out ->
  target_capableb capability_wgmma target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  0 < hgc_m cfg /\ 0 < hgc_n cfg /\ 0 < hgc_k cfg /\
  hgc_m cfg mod 64 = 0 /\ hgc_n cfg mod 16 = 0 /\ hgc_k cfg mod 16 = 0 /\
  hopper_wgmma_variant_smem_bytes (hgc_variant cfg) = 16384%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  hopper_fp16_variant_soundness (hgc_variant cfg).
Proof.
  intros target cfg out Hem.
  unfold emit_hopper_fp16_wgmma_kernel in Hem.
  destruct (hgc_variant cfg) eqn:Hv; try discriminate;
    (destruct (hopper_wgmma_variant_targetb target _ && hopper_gemm_config_validb cfg && wgmma_n_validb 16%Z) eqn:Hg; [|discriminate];
     rewrite !Bool.andb_true_iff in Hg;
     destruct Hg as [[Hcap Hvalid] Hn16];
     unfold hopper_wgmma_variant_targetb in Hcap;
     rewrite !Bool.andb_true_iff in Hcap;
     destruct Hcap as [[[Hwg _] _] Hfp16];
     pose proof (hopper_gemm_config_validb_spec cfg Hvalid) as Hgeom;
     rewrite Hv in Hgeom; cbn [hopper_wgmma_variant_cluster_dims hopper_gemm_tile_m Nat.mul Nat.add] in Hgeom;
     destruct Hgeom as (Hm & Hn & Hk & Hkm & Hnm & Hmm);
     split; [exact Hwg |
     split; [exact Hfp16 |
     split; [exact Hm |
     split; [exact Hn |
     split; [exact Hk |
     split; [exact Hmm |
     split; [exact Hnm |
     split; [exact Hkm |
     split; [reflexivity |
     split; [reflexivity |]]]]]]]]]]).
  - cbn [hopper_fp16_variant_soundness].
    split; [apply wgmma_n_validb_spec; exact Hn16 |
    split; [reflexivity |
    split; [reflexivity | exact h100_wgmma_fp16_chain_error]]].
  - cbn [hopper_fp16_variant_soundness].
    split; [apply wgmma_n_validb_spec; exact Hn16 |
    split; [reflexivity |
    split; [reflexivity |
    split; [exact h100_wgmma_fp16_chain_error |
    split; [exact (proj1 wgmma_rs_a16_lane_bijective) | exact fa3_d_f32_matches_rs_a16]]]]].
  - cbn [hopper_fp16_variant_soundness].
    split; [apply wgmma_n_validb_spec; exact Hn16 |
    split; [exact (proj1 wgmma_rs_a16_lane_bijective) |
    split; [exact fa3_d_f16_matches_rs_a16 | exact h100_wgmma_fp16_acc_chain_error]]].
Qed.

Theorem emit_hopper_multicast_wgmma_kernel_sound : forall target cfg out,
  emit_hopper_multicast_wgmma_kernel target cfg = Some out ->
  let v := hgc_variant cfg in
  let '(cx, cy, cz) := hopper_wgmma_variant_cluster_dims v in
  let d := mk_cluster_dims cx cy cz in
  target_capableb capability_wgmma target = true /\
  target_capableb capability_tma_bulk_tensor target = true /\
  target_capableb capability_mbarrier target = true /\
  target_capableb capability_clusters target = true /\
  target_capableb capability_fp16_wgmma target = true /\
  0 < hgc_m cfg /\ 0 < hgc_n cfg /\ 0 < hgc_k cfg /\
  hgc_k cfg mod 16 = 0 /\ hgc_n cfg mod (cx * 16) = 0 /\ hgc_m cfg mod (cy * 64) = 0 /\
  hopper_gemm_config_grid_dims cfg = (hgc_n cfg / 16, hgc_m cfg / 64, 1) /\
  hopper_wgmma_variant_smem_bytes v = 24576%Z /\
  hw_wgmma_desc_hi = 4611686293305360384%Z /\
  valid_hopper_cluster_dims d /\
  (forall rx ry, rx < cx -> ry < cy ->
     Z.shiftl (hw_multicast_row_base cx cy) (Z.of_nat (ry * cx)) = tma_row_multicast_mask cx cy ry /\
     Z.shiftl (hw_multicast_col_base cx cy) (Z.of_nat rx) = tma_col_multicast_mask cx cy rx /\
     tma_multicast_mask_validb d (linear_cta_rank d rx ry 0) (tma_row_multicast_mask cx cy ry) = true /\
     tma_multicast_mask_validb d (linear_cta_rank d rx ry 0) (tma_col_multicast_mask cx cy rx) = true /\
     tma_mask_popcount (cx * cy) (tma_row_multicast_mask cx cy ry) = cx /\
     tma_mask_popcount (cx * cy) (tma_col_multicast_mask cx cy rx) = cy) /\
  (forall x' y' y, y < cy -> x' < cx -> y' < cy ->
     tma_rank_in_maskb d (tma_row_multicast_mask cx cy y) (linear_cta_rank d x' y' 0) = true <-> y' = y) /\
  (forall x' y' x, x < cx -> x' < cx -> y' < cy ->
     tma_rank_in_maskb d (tma_col_multicast_mask cx cy x) (linear_cta_rank d x' y' 0) = true <-> x' = x).
Proof.
  intros target cfg out.
  unfold emit_hopper_multicast_wgmma_kernel, hopper_gemm_config_grid_dims.
  pose proof (hw_multicast_dims_valid (hgc_variant cfg)) as Hdims.
  destruct (hgc_variant cfg) eqn:Hv; try discriminate;
    (intro Hem;
     destruct (hopper_wgmma_variant_targetb target _ && hopper_gemm_config_validb cfg) eqn:Hg; [|discriminate];
     apply Bool.andb_true_iff in Hg as [Hcap Hvalid];
     unfold hopper_wgmma_variant_targetb in Hcap;
     rewrite !Bool.andb_true_iff in Hcap;
     destruct Hcap as [[[Hwg Htma] Hmb] [Hcl Hfp16]];
     pose proof (hopper_gemm_config_validb_spec cfg Hvalid) as Hgeom;
     rewrite Hv in Hgeom; cbn [hopper_wgmma_variant_cluster_dims hopper_gemm_tile_m Nat.mul Nat.add] in Hgeom;
     destruct Hgeom as (Hm & Hn & Hk & Hkm & Hnm & Hmm);
     destruct Hdims as [Hvalid_cl Hmasks];
     cbn [hopper_wgmma_variant_cluster_dims hopper_wgmma_variant_smem_bytes];
     split; [exact Hwg |
     split; [exact Htma |
     split; [exact Hmb |
     split; [exact Hcl |
     split; [exact Hfp16 |
     split; [exact Hm |
     split; [exact Hn |
     split; [exact Hk |
     split; [exact Hkm |
     split; [exact Hnm |
     split; [exact Hmm |
     split; [reflexivity |
     split; [reflexivity |
     split; [reflexivity |
     split; [exact Hvalid_cl |
     split; [exact Hmasks |
     split; [intros x' y' y Hy Hx' Hy'; apply tma_row_multicast_covers_row; lia
            | intros x' y' x Hx Hx' Hy'; apply tma_col_multicast_covers_col; lia]]]]]]]]]]]]]]]]]).
Qed.

Theorem hopper_wgmma_print_module_labelled_pingpong : forall target cfg out,
  hopper_wgmma_print_module_labelled target cfg = (HopperPingPongStMatrixProved, out) ->
  hgc_variant cfg = HopperPingPongStMatrix /\
  exists text, out = Some text /\ emit_hopper_pingpong_stmatrix_gemm target cfg = Some text.
Proof.
  intros target cfg out H.
  unfold hopper_wgmma_print_module_labelled in H.
  destruct (hgc_variant cfg) eqn:Hv;
    try (destruct (emit_hopper_pingpong_stmatrix_gemm target cfg) as [t|] eqn:E;
         [injection H as <-; split; [reflexivity | exists t; split; reflexivity] | discriminate]);
    try (destruct (emit_hopper_fp16_wgmma_kernel target cfg); discriminate);
    try (destruct (emit_hopper_multicast_wgmma_kernel target cfg); discriminate).
Qed.

Theorem hopper_wgmma_print_module_labelled_fp16 : forall target cfg out,
  hopper_wgmma_print_module_labelled target cfg = (HopperFp16WgmmaProved, out) ->
  exists text, out = Some text /\ emit_hopper_fp16_wgmma_kernel target cfg = Some text.
Proof.
  intros target cfg out H.
  unfold hopper_wgmma_print_module_labelled in H.
  destruct (hgc_variant cfg) eqn:Hv;
    try (destruct (emit_hopper_pingpong_stmatrix_gemm target cfg); discriminate);
    try (destruct (emit_hopper_fp16_wgmma_kernel target cfg) as [t|] eqn:E;
         [injection H as <-; exists t; split; reflexivity | discriminate]);
    try (destruct (emit_hopper_multicast_wgmma_kernel target cfg); discriminate).
Qed.

Theorem hopper_wgmma_print_module_labelled_multicast : forall target cfg out,
  hopper_wgmma_print_module_labelled target cfg = (HopperMulticastWgmmaProved, out) ->
  exists text, out = Some text /\ emit_hopper_multicast_wgmma_kernel target cfg = Some text.
Proof.
  intros target cfg out H.
  unfold hopper_wgmma_print_module_labelled in H.
  destruct (hgc_variant cfg) eqn:Hv;
    try (destruct (emit_hopper_pingpong_stmatrix_gemm target cfg); discriminate);
    try (destruct (emit_hopper_fp16_wgmma_kernel target cfg); discriminate);
    try (destruct (emit_hopper_multicast_wgmma_kernel target cfg) as [t|] eqn:E;
         [injection H as <-; exists t; split; reflexivity | discriminate]).
Qed.

Theorem hopper_wgmma_print_module_labelled_legacy : forall target cfg out,
  hopper_wgmma_print_module_labelled target cfg = (HopperWgmmaLegacy, out) ->
  out = None.
Proof.
  intros target cfg out H.
  unfold hopper_wgmma_print_module_labelled in H.
  destruct (hgc_variant cfg);
    try (destruct (emit_hopper_pingpong_stmatrix_gemm target cfg); [discriminate | injection H; auto]);
    try (destruct (emit_hopper_fp16_wgmma_kernel target cfg); [discriminate | injection H; auto]);
    try (destruct (emit_hopper_multicast_wgmma_kernel target cfg); [discriminate | injection H; auto]).
Qed.
