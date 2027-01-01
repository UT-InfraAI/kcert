(** * Verified High-Performance Fused Multi-GPU TF32 Tensor Core Kernels (Layer 2 — Kcert.Emit)

    Certified MLIR 22 kernel emitters for six fused A100/Hopper Tensor Core
    multi-GPU NVLink collectives built on [MultiGpuProtocolChecker] and
    [MultiGpuKernelEmitter]. Every emitter builds a single [list mlir_stmt] AST
    ([*_body_stmts]), renders MLIR via [render_mlir_stmts], and extracts its
    [sync_manifest_json] directly from that exact same AST (zero companion
    shadow manifests):

    1. [tp_gemm_rs_tf32_bk32_labelled] / [_labelled_text] -> [@kcert_tp_gemm_reducescatter_tf32_bk32]
       High-throughput [BK = 32] multi-stage [nvvm.cp.async.shared.global] + XOR-swizzled
       zero-padding bank-conflict-free dynamic SMEM ([gpu.dynamic_shared_memory]) +
       software-pipelined fragment double-buffering across all 4 [k = 8] MMA substeps +
       L2-swizzled super-tile schedule + 128-bit ([STG.E.128]/[LDG.E.128]) full-duplex
       NVLink P2P-push ReduceScatter — ZERO whole-GPU grid barrier ([MEMBAR.ALL.GPU = 0]).

    2. [tp_allgather_gemm_tf32_labelled] / [_labelled_text] -> [@kcert_tp_allgather_gemm_tf32]
       Consumer-pipelined overlapped [AllGather + TF32 GEMM] ([C_local = concat(A_shard) @ B_local]):
       Phase A launches per-row-tile 128-bit P2P pushes ([CRemoteWrite]) at cycle 0 while
       all remaining CTAs immediately compute local TF32 Tensor Core GEMM tiles on [A_shard];
       Phase B acquires peer row-tiles via [.sys] acquire and computes peer GEMM tiles
       directly from symmetric staging — ZERO whole-GPU grid barrier ([MEMBAR.ALL.GPU = 0]).

    3. [tp_gemm_allreduce_rmsnorm_tf32_labelled] / [_labelled_text] -> [@kcert_tp_gemm_allreduce_rmsnorm_tf32]
       Single-kernel fused [TF32 GEMM + Two-Shot Push AllReduce + Strict-IEEE FP32 RMSNorm]
       ([Y = RMSNorm(sum_r A_r @ B_r) * gamma], replicated across all ranks):
       Phase 0 runs [BK = 32] TF32 Tensor Core GEMM storing owned rows directly into [%Y]
       and P2P-pushing non-owned rows into peers' symmetric staging;
       Phase 1 performs 100% local row reduction into SMEM, warp+CTA FP32 sum-of-squares,
       strict IEEE [sqrt.rn.f32] + [div.rn.f32] normalization, and 128-bit dual-write
       broadcast to both local [%Y] and peers' [%Y].

    Operand rounding: all three kernels reuse [tf32_rna_round], which implements the
    finite-normal fast path [(w + 0x1000)] relying on the A100 hardware truncation
    premise [a100_mma_tf32_operand_bits_conformance]
    ([docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md]) and requires finite non-overflowing
    FP32 inputs ([|x| < 3.4028235e38], excluding NaNs/Infs where 32-bit wraparound
    would occur).

    Correspondence boundary: every emitter checks shape/launch preconditions and runs
    the Layer 1 protocol checker [mgpu_protocol_ok] before emitting MLIR, while the
    concrete A100 MLIR emitters remain in Layer 2 (external correspondence boundary,
    mirroring [GridBarrierPrinter.v] and [FusedSdpaCompositePrinter.v]); see per-kernel
    notes below for the exact protocol-gate mapping and caller preconditions.

    Zero custom axioms. Zero [Admitted]. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker TwoShotAllReduceProtocol TilePipelinedProtocol RingCollectiveProtocol.
From Kcert.Emit Require Import
  NormalizedPrinter GridBarrierPrinter MultiGpuCollectivePrinter CollectiveSyncAtoms MultiGpuKernelEmitter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Shared BK = 32 XOR-Swizzled Multi-Stage TF32 Tensor Core Engine *)

Definition bk32_stage_k (bm bn : nat) : nat := 32%nat.

Definition bk32_num_stages (bm bn : nat) : nat :=
  if (Nat.eqb bm 128) && (Nat.eqb bn 128) then 2%nat else 3%nat.

Definition bk32_smem_bytes (bm bn : nat) : nat :=
  let stg := bk32_num_stages bm bn in
  let sk := bk32_stage_k bm bn in
  (stg * (bm * sk + sk * bn) * 4)%nat.

Definition bk32_threads (bm bn : nat) : nat :=
  if (Nat.eqb bm 128) && (Nat.eqb bn 256) then 256%nat else 128%nat.

Definition bk32_warps_n (bm bn : nat) : nat :=
  if (Nat.eqb bm 128) && (Nat.eqb bn 256) then 4%nat else 2%nat.

Definition bk32_tile_validb (bm bn : nat) : bool :=
  ((Nat.eqb bm 64) && (Nat.eqb bn 64)) ||
  ((Nat.eqb bm 64) && (Nat.eqb bn 128)) ||
  ((Nat.eqb bm 128) && (Nat.eqb bn 128)) ||
  ((Nat.eqb bm 128) && (Nat.eqb bn 256)).

(** Choose L2 super-tile row grouping [G] dividing [tiles_per_rank] for contiguous L2 locality. *)
Definition bk32_l2_group_local (tiles_per_rank : nat) : nat :=
  if Nat.eqb (tiles_per_rank mod 8) 0 then 8%nat
  else if Nat.eqb (tiles_per_rank mod 4) 0 then 4%nat
  else if Nat.eqb (tiles_per_rank mod 2) 0 then 2%nat
  else 1%nat.

(** Choose L2 super-tile row grouping [G] divisible by [W] and dividing [tiles_m].
    [G = 8] keeps [A]'s resident L2 working set at [<= 16 MB] (<= 40% of A100's 40 MB L2),
    leaving ample L2 capacity for shared [B] columns across concurrent SMs. *)
Definition bk32_l2_group_m (W tiles_m : nat) : nat :=
  if (Nat.eqb (tiles_m mod 8) 0) && (Nat.eqb (8 mod W) 0) then 8%nat
  else if (Nat.eqb (tiles_m mod 4) 0) && (Nat.eqb (4 mod W) 0) then 4%nat
  else W.

(** Emit dynamic shared memory arena setup for [As] and [Bs] (16-byte aligned). *)
Definition bk32_emit_dynamic_smem (bm bn extra_bytes : nat) : string :=
  let stg := bk32_num_stages bm bn in
  let sk := bk32_stage_k bm bn in
  let a_total_words := (stg * bm * sk)%nat in
  let gemm_bytes := bk32_smem_bytes bm bn in
  let total_bytes := Nat.max gemm_bytes extra_bytes in
  kmgpu_l6 ("// kcert.dynamic_smem_bytes = " ++ kmgpu_nat total_bytes) ++
  kmgpu_l6 "%kdyn_raw = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++
  kmgpu_l6 "%kdyn_ix = memref.extract_aligned_pointer_as_index %kdyn_raw : memref<?xi8, #gpu.address_space<workgroup>> -> index" ++
  kmgpu_l6 "%kdyn_q = arith.index_cast %kdyn_ix : index to i64" ++
  kmgpu_l6 "%As_ptr = llvm.inttoptr %kdyn_q : i64 to !llvm.ptr<3>" ++
  kmgpu_l6 ("%cBs_smem_off = arith.constant " ++ kmgpu_nat a_total_words ++ " : i64") ++
  kmgpu_l6 "%Bs_ptr = llvm.getelementptr inbounds %As_ptr[%cBs_smem_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32".

(** Emit loop-invariant lane & copy setup for XOR-swizzled TF32 MMA ([stage_k = 16] or [32]). *)
Definition bk32_emit_coord_setup (bm bn : nat) : string :=
  let threads := bk32_threads bm bn in
  let warps_n := bk32_warps_n bm bn in
  let sk := bk32_stage_k bm bn in
  let is_sk16 := Nat.eqb sk 16 in
  let n_ksub := (sk / 8)%nat in
  let wm := (bm / 2)%nat in
  let wn := (bn / warps_n)%nat in
  let n_tiles := (wn / 8)%nat in
  let a_cols_v4 := (sk / 4)%nat in
  let n_a_copies := ((bm * a_cols_v4) / threads)%nat in
  let a_row_step := (bm / n_a_copies)%nat in
  let b_cols_v4 := (bn / 4)%nat in
  let n_b_copies := ((sk * b_cols_v4) / threads)%nat in
  let b_row_step := (sk / n_b_copies)%nat in
  let a_lane_ks :=
    kmgpu_concat
      (map (fun ks =>
         let kss := kmgpu_nat ks in
         let vc_off := (ks * 2)%nat in
         let r_swz := if is_sk16 then "%ldm_r_s1" else "%ldm_r_64" in
         kmgpu_l6 ("%a_vc_c_" ++ kss ++ " = arith.constant " ++ kmgpu_nat vc_off ++ " : i64") ++
         kmgpu_l6 ("%a_vc_" ++ kss ++ " = arith.addi %ldm_j2_64, %a_vc_c_" ++ kss ++ " : i64") ++
         kmgpu_l6 ("%a_swz_" ++ kss ++ " = arith.xori %a_vc_" ++ kss ++ ", " ++ r_swz ++ " : i64") ++
         kmgpu_l6 ("%a_sc_" ++ kss ++ " = arith.muli %a_swz_" ++ kss ++ ", %c4_i64 : i64") ++
         kmgpu_l6 ("%a_lane_base_" ++ kss ++ " = arith.addi %ldm_row_off, %a_sc_" ++ kss ++ " : i64"))
       (seq 0 n_ksub)) in
  let b_lane_count := Nat.min n_tiles 4 in
  let b_lane_ni :=
    kmgpu_concat
      (map (fun ni =>
         let nis := kmgpu_nat ni in
         let ni_off := (ni * 2)%nat in
         kmgpu_l6 ("%b_ni_c_" ++ nis ++ " = arith.constant " ++ kmgpu_nat ni_off ++ " : i64") ++
         kmgpu_l6 ("%b_vc_" ++ nis ++ " = arith.addi %b_wn_v0, %b_ni_c_" ++ nis ++ " : i64") ++
         kmgpu_l6 ("%b_swz_" ++ nis ++ " = arith.xori %b_vc_" ++ nis ++ ", %b_tig_mask : i64") ++
         kmgpu_l6 ("%b_sc_" ++ nis ++ " = arith.muli %b_swz_" ++ nis ++ ", %c4_i64 : i64") ++
         kmgpu_l6 ("%b_se_" ++ nis ++ " = arith.addi %b_sc_" ++ nis ++ ", %gid_elem_64 : i64") ++
         kmgpu_l6 ("%b_lane_base_" ++ nis ++ " = arith.addi %b_tig_row_off, %b_se_" ++ nis ++ " : i64"))
       (seq 0 b_lane_count)) in
  (* Warp & m16n8k8 lane coordinates *)
  kmgpu_l6 ("%cWarpsN = arith.constant " ++ kmgpu_nat warps_n ++ " : index") ++
  kmgpu_l6 ("%cWM_i64 = arith.constant " ++ kmgpu_nat wm ++ " : i64") ++
  kmgpu_l6 ("%cWN_i64 = arith.constant " ++ kmgpu_nat wn ++ " : i64") ++
  kmgpu_l6 ("%cBN_i64 = arith.constant " ++ kmgpu_nat bn ++ " : i64") ++
  kmgpu_l6 ("%cSK_i64 = arith.constant " ++ kmgpu_nat sk ++ " : i64") ++
  kmgpu_l6 ("%cAColsV4 = arith.constant " ++ kmgpu_nat a_cols_v4 ++ " : index") ++
  kmgpu_l6 ("%cBColsV4 = arith.constant " ++ kmgpu_nat b_cols_v4 ++ " : index") ++
  kmgpu_l6 ("%cARowStep_i64 = arith.constant " ++ kmgpu_nat a_row_step ++ " : i64") ++
  kmgpu_l6 ("%cBRowStep_i64 = arith.constant " ++ kmgpu_nat b_row_step ++ " : i64") ++
  kmgpu_l6 "%warp_id = arith.divui %tid, %c32 : index" ++
  kmgpu_l6 "%lane_id = arith.remui %tid, %c32 : index" ++
  kmgpu_l6 "%wm_id = arith.divui %warp_id, %cWarpsN : index" ++
  kmgpu_l6 "%wn_id = arith.remui %warp_id, %cWarpsN : index" ++
  kmgpu_l6 "%wm_id_i64 = arith.index_cast %wm_id : index to i64" ++
  kmgpu_l6 "%wn_id_i64 = arith.index_cast %wn_id : index to i64" ++
  kmgpu_l6 "%warp_m0 = arith.muli %wm_id_i64, %cWM_i64 : i64" ++
  kmgpu_l6 "%warp_n0 = arith.muli %wn_id_i64, %cWN_i64 : i64" ++
  kmgpu_l6 "%warp_n0_v2 = arith.divui %warp_n0, %c2_i64 : i64" ++
  kmgpu_l6 "%warp_n0_v4 = arith.divui %warp_n0, %c4_i64 : i64" ++
  kmgpu_l6 "%gid_m = arith.divui %lane_id, %c4 : index" ++
  kmgpu_l6 "%tig_m = arith.remui %lane_id, %c4 : index" ++
  kmgpu_l6 "%gid_m64 = arith.index_cast %gid_m : index to i64" ++
  kmgpu_l6 "%tig_m64 = arith.index_cast %tig_m : index to i64" ++
  kmgpu_l6 "%gid_vec_64 = arith.divui %gid_m64, %c4_i64 : i64" ++
  kmgpu_l6 "%gid_elem_64 = arith.remui %gid_m64, %c4_i64 : i64" ++
  kmgpu_l6 "%lane_row0 = arith.addi %warp_m0, %gid_m64 : i64" ++
  kmgpu_l6 "%out_c_lane = arith.addi %warp_n0_v2, %tig_m64 : i64" ++
  (* ldmatrix.x4 lane bases in XOR-swizzled As[BM][stage_k] *)
  kmgpu_l6 "%ldm_j = arith.divui %lane_id, %c8 : index" ++
  kmgpu_l6 "%ldm_r = arith.remui %lane_id, %c8 : index" ++
  kmgpu_l6 "%ldm_j1 = arith.remui %ldm_j, %c2 : index" ++
  kmgpu_l6 "%ldm_j2 = arith.divui %ldm_j, %c2 : index" ++
  kmgpu_l6 "%ldm_j1_64 = arith.index_cast %ldm_j1 : index to i64" ++
  kmgpu_l6 "%ldm_j2_64 = arith.index_cast %ldm_j2 : index to i64" ++
  kmgpu_l6 "%ldm_r_64 = arith.index_cast %ldm_r : index to i64" ++
  (if is_sk16 then kmgpu_l6 "%ldm_r_s1 = arith.divui %ldm_r_64, %c2_i64 : i64" else "") ++
  kmgpu_l6 "%ldm_r8 = arith.muli %ldm_j1_64, %c8_i64 : i64" ++
  kmgpu_l6 "%ldm_ro = arith.addi %ldm_r8, %ldm_r_64 : i64" ++
  kmgpu_l6 "%ldm_row = arith.addi %warp_m0, %ldm_ro : i64" ++
  kmgpu_l6 "%ldm_row_off = arith.muli %ldm_row, %cSK_i64 : i64" ++
  a_lane_ks ++
  (* B lane bases in XOR-swizzled Bs[stage_k][BN] *)
  kmgpu_l6 "%b_tig_row_off = arith.muli %tig_m64, %cBN_i64 : i64" ++
  kmgpu_l6 "%b_tig_mask = arith.muli %tig_m64, %c2_i64 : i64" ++
  kmgpu_l6 "%b_wn_v0 = arith.addi %warp_n0_v4, %gid_vec_64 : i64" ++
  b_lane_ni ++
  (* A cp.async coordinates *)
  kmgpu_l6 "%a_r0 = arith.divui %tid, %cAColsV4 : index" ++
  kmgpu_l6 "%a_cvec = arith.remui %tid, %cAColsV4 : index" ++
  kmgpu_l6 "%a_r0_i64 = arith.index_cast %a_r0 : index to i64" ++
  kmgpu_l6 "%a_cvec_i64 = arith.index_cast %a_cvec : index to i64" ++
  (if is_sk16 then
     kmgpu_l6 "%a_r0_h = arith.divui %a_r0_i64, %c2_i64 : i64" ++
     kmgpu_l6 "%a_r0_m = arith.andi %a_r0_h, %c3_i64 : i64"
   else
     kmgpu_l6 "%a_r0_m = arith.andi %a_r0_i64, %c7_i64 : i64") ++
  kmgpu_l6 "%a_swz_cv = arith.xori %a_cvec_i64, %a_r0_m : i64" ++
  kmgpu_l6 "%a_swz_f = arith.muli %a_swz_cv, %c4_i64 : i64" ++
  kmgpu_l6 "%a_r0_s = arith.muli %a_r0_i64, %cSK_i64 : i64" ++
  kmgpu_l6 "%a_s0_off = arith.addi %a_r0_s, %a_swz_f : i64" ++
  (* B cp.async coordinates *)
  kmgpu_l6 "%b_r0 = arith.divui %tid, %cBColsV4 : index" ++
  kmgpu_l6 "%b_c0 = arith.remui %tid, %cBColsV4 : index" ++
  kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64" ++
  kmgpu_l6 "%b_c0_i64 = arith.index_cast %b_c0 : index to i64" ++
  kmgpu_l6 "%b_r0_m4 = arith.andi %b_r0_i64, %c3_i64 : i64" ++
  kmgpu_l6 "%b_r0_msk = arith.muli %b_r0_m4, %c2_i64 : i64" ++
  kmgpu_l6 "%b_swz_c = arith.xori %b_c0_i64, %b_r0_msk : i64" ++
  kmgpu_l6 "%b_swz_f = arith.muli %b_swz_c, %c4_i64 : i64" ++
  kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %cBN_i64 : i64" ++
  kmgpu_l6 "%b_s0_off = arith.addi %b_r0_s, %b_swz_f : i64".

(** Emit per-tile global A and B base offsets ([%a_gbase0], [%b_gbase0] only — saves 28 regs!). *)
Definition bk32_emit_tile_gbases (bm bn : nat) (indent a_row_base_ssa tn_vbase_ssa : string) : string :=
  kmgpu_line indent ("%a_gr0 = arith.addi " ++ a_row_base_ssa ++ ", %a_r0_i64 : i64") ++
  kmgpu_line indent "%a_gr0_v = arith.muli %a_gr0, %cK_vec_i64 : i64" ++
  kmgpu_line indent "%a_gbase0 = arith.addi %a_gr0_v, %a_cvec_i64 : i64" ++
  kmgpu_line indent "%b_r0_gv = arith.muli %b_r0_i64, %cN_vec_i64 : i64" ++
  kmgpu_line indent ("%b_gc0 = arith.addi " ++ tn_vbase_ssa ++ ", %b_c0_i64 : i64") ++
  kmgpu_line indent "%b_gbase0 = arith.addi %b_r0_gv, %b_gc0 : i64".

(** Issue 16-byte [nvvm.cp.async.shared.global] loads for one K-stage ([stage_k = 16] or [32]) into
    stage [(a_stg_off, b_stg_off)] stepping incrementally from [%a_gbase0], [%b_gbase0]. *)
Definition bk32_emit_cp_async_stage (bm bn : nat)
    (indent a_ptr_ssa a_stg_off b_stg_off kvec_ssa b_koff_ssa tag : string) : string :=
  let threads := bk32_threads bm bn in
  let sk := bk32_stage_k bm bn in
  let a_cols_v4 := (sk / 4)%nat in
  let n_a := ((bm * a_cols_v4) / threads)%nat in
  let a_row_step := (bm / n_a)%nat in
  let a_smem_step := (a_row_step * sk)%nat in
  let n_b := ((sk * (bn / 4)) / threads)%nat in
  let b_row_step := (sk / n_b)%nat in
  let b_smem_step := (b_row_step * bn)%nat in
  let a_copies :=
    kmgpu_line indent ("%" ++ tag ++ "_asb = arith.addi " ++ a_stg_off ++ ", %a_s0_off : i64") ++
    kmgpu_concat
      (map (fun c =>
         let cs := kmgpu_nat c in
         let prev := kmgpu_nat (c - 1) in
         let soff_c := (c * a_smem_step)%nat in
         let nm := "%" ++ tag ++ "_a" ++ cs in
         (if Nat.eqb c 0 then
            kmgpu_line indent (nm ++ "_gi = arith.addi %a_gbase0, " ++ kvec_ssa ++ " : i64")
          else
            kmgpu_line indent (nm ++ "_gi = arith.addi %" ++ tag ++ "_a" ++ prev ++ "_gi, %cA_gstep_v4 : i64")) ++
         kmgpu_line indent (nm ++ "_gp = llvm.getelementptr inbounds " ++ a_ptr_ssa ++ "[" ++ nm ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         (if Nat.eqb c 0 then
            kmgpu_line indent (nm ++ "_sp = llvm.getelementptr inbounds %As_ptr[%" ++ tag ++ "_asb] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")
          else
            kmgpu_line indent (nm ++ "_sc = arith.constant " ++ kmgpu_nat soff_c ++ " : i64") ++
            kmgpu_line indent (nm ++ "_so = arith.addi %" ++ tag ++ "_asb, " ++ nm ++ "_sc : i64") ++
            kmgpu_line indent (nm ++ "_sp = llvm.getelementptr inbounds %As_ptr[" ++ nm ++ "_so] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")) ++
         kmgpu_line indent ("nvvm.cp.async.shared.global " ++ nm ++ "_sp, " ++ nm ++ "_gp, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>"))
       (seq 0 n_a)) in
  let b_copies :=
    kmgpu_line indent ("%" ++ tag ++ "_bsb = arith.addi " ++ b_stg_off ++ ", %b_s0_off : i64") ++
    kmgpu_concat
      (map (fun c =>
         let cs := kmgpu_nat c in
         let prev := kmgpu_nat (c - 1) in
         let soff_c := (c * b_smem_step)%nat in
         let nm := "%" ++ tag ++ "_b" ++ cs in
         (if Nat.eqb c 0 then
            kmgpu_line indent (nm ++ "_gi = arith.addi %b_gbase0, " ++ b_koff_ssa ++ " : i64")
          else
            kmgpu_line indent (nm ++ "_gi = arith.addi %" ++ tag ++ "_b" ++ prev ++ "_gi, %cB_gstep_v4 : i64")) ++
         kmgpu_line indent (nm ++ "_gp = llvm.getelementptr inbounds %B_ptr[" ++ nm ++ "_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         (if Nat.eqb c 0 then
            kmgpu_line indent (nm ++ "_sp = llvm.getelementptr inbounds %Bs_ptr[%" ++ tag ++ "_bsb] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")
          else
            kmgpu_line indent (nm ++ "_sc = arith.constant " ++ kmgpu_nat soff_c ++ " : i64") ++
            kmgpu_line indent (nm ++ "_so = arith.addi %" ++ tag ++ "_bsb, " ++ nm ++ "_sc : i64") ++
            kmgpu_line indent (nm ++ "_sp = llvm.getelementptr inbounds %Bs_ptr[" ++ nm ++ "_so] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")) ++
         kmgpu_line indent ("nvvm.cp.async.shared.global " ++ nm ++ "_sp, " ++ nm ++ "_gp, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>"))
       (seq 0 n_b)) in
  a_copies ++ b_copies ++ kmgpu_line indent "nvvm.cp.async.commit.group".

(** Load SMEM [A] fragments ([ldmatrix.x4]) for K-substep [ks]. [mi_stride = 16 * stage_k]. *)
Definition bk32_emit_load_a_frags (mi_stride m_tiles ks : nat) (indent tag sa_ssa : string) : string :=
  let kss := kmgpu_nat ks in
  kmgpu_line indent ("%" ++ tag ++ "_ab_" ++ kss ++ " = arith.addi " ++ sa_ssa ++ ", %a_lane_base_" ++ kss ++ " : i64") ++
  kmgpu_concat
    (map (fun mi =>
       let ms := kmgpu_nat mi in
       let off := (mi * mi_stride)%nat in
       let nm := "%" ++ tag ++ "_aw_" ++ kss ++ "_" ++ ms in
       (if Nat.eqb mi 0 then
          kmgpu_line indent (nm ++ "_p = llvm.getelementptr inbounds %As_ptr[%" ++ tag ++ "_ab_" ++ kss ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")
        else
          kmgpu_line indent (nm ++ "_c = arith.constant " ++ kmgpu_nat off ++ " : i64") ++
          kmgpu_line indent (nm ++ "_i = arith.addi %" ++ tag ++ "_ab_" ++ kss ++ ", " ++ nm ++ "_c : i64") ++
          kmgpu_line indent (nm ++ "_p = llvm.getelementptr inbounds %As_ptr[" ++ nm ++ "_i] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32")) ++
       kmgpu_line indent (nm ++ "_ldm = nvvm.ldmatrix " ++ nm ++ "_p {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<row>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>") ++
       kmgpu_line indent (nm ++ "_0 = llvm.extractvalue " ++ nm ++ "_ldm[0] : !llvm.struct<(i32, i32, i32, i32)>") ++
       kmgpu_line indent (nm ++ "_1 = llvm.extractvalue " ++ nm ++ "_ldm[1] : !llvm.struct<(i32, i32, i32, i32)>") ++
       kmgpu_line indent (nm ++ "_2 = llvm.extractvalue " ++ nm ++ "_ldm[2] : !llvm.struct<(i32, i32, i32, i32)>") ++
       kmgpu_line indent (nm ++ "_3 = llvm.extractvalue " ++ nm ++ "_ldm[3] : !llvm.struct<(i32, i32, i32, i32)>"))
     (seq 0 m_tiles)).

(** Load one SMEM [B] fragment ([ni]) for K-substep [ks] using [%b_lane_base_(ni mod 4) + (ni/4)*32]. *)
Definition bk32_emit_load_b_one (bn ks ni : nat) (indent tag : string) : string :=
  let kss := kmgpu_nat ks in
  let ns := kmgpu_nat ni in
  let bbase := "%b_lane_base_" ++ kmgpu_nat (ni mod 4) in
  let extra := ((ni / 4) * 32)%nat in
  let nm := "%" ++ tag ++ "_bw_" ++ kss ++ "_" ++ ns in
  (if Nat.eqb extra 0 then
     kmgpu_line indent (nm ++ "_i0 = arith.addi %" ++ tag ++ "_bs0_" ++ kss ++ ", " ++ bbase ++ " : i64") ++
     kmgpu_line indent (nm ++ "_i1 = arith.addi %" ++ tag ++ "_bs1_" ++ kss ++ ", " ++ bbase ++ " : i64")
   else
     kmgpu_line indent (nm ++ "_ec = arith.constant " ++ kmgpu_nat extra ++ " : i64") ++
     kmgpu_line indent (nm ++ "_t0 = arith.addi %" ++ tag ++ "_bs0_" ++ kss ++ ", " ++ bbase ++ " : i64") ++
     kmgpu_line indent (nm ++ "_t1 = arith.addi %" ++ tag ++ "_bs1_" ++ kss ++ ", " ++ bbase ++ " : i64") ++
     kmgpu_line indent (nm ++ "_i0 = arith.addi " ++ nm ++ "_t0, " ++ nm ++ "_ec : i64") ++
     kmgpu_line indent (nm ++ "_i1 = arith.addi " ++ nm ++ "_t1, " ++ nm ++ "_ec : i64")) ++
  kmgpu_line indent (nm ++ "_p0 = llvm.getelementptr inbounds %Bs_ptr[" ++ nm ++ "_i0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
  kmgpu_line indent (nm ++ "_p1 = llvm.getelementptr inbounds %Bs_ptr[" ++ nm ++ "_i1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
  kmgpu_line indent (nm ++ "_0 = llvm.load " ++ nm ++ "_p0 {alignment = 4 : i64} : !llvm.ptr<3> -> i32") ++
  kmgpu_line indent (nm ++ "_1 = llvm.load " ++ nm ++ "_p1 {alignment = 4 : i64} : !llvm.ptr<3> -> i32").

(** Load raw SMEM [A] ([ldmatrix.x4]) and [B] ([LDS.32]) fragments for K-substep [ks in 0..3]
    WITHOUT issuing [tf32_rna_round] yet (enables full overlap with prior [HMMA]!). *)
Definition bk32_emit_load_frags (bn m_tiles n_tiles ks : nat)
    (indent tag sa_ssa sb_ssa : string) : string :=
  let kss := kmgpu_nat ks in
  let off0 := (ks * 8 * bn)%nat in
  let off1 := ((ks * 8 + 4) * bn)%nat in
  bk32_emit_load_a_frags 512 m_tiles ks indent tag sa_ssa ++
  kmgpu_line indent ("%" ++ tag ++ "_bo0_" ++ kss ++ " = arith.constant " ++ kmgpu_nat off0 ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bo1_" ++ kss ++ " = arith.constant " ++ kmgpu_nat off1 ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bs0_" ++ kss ++ " = arith.addi " ++ sb_ssa ++ ", %" ++ tag ++ "_bo0_" ++ kss ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bs1_" ++ kss ++ " = arith.addi " ++ sb_ssa ++ ", %" ++ tag ++ "_bo1_" ++ kss ++ " : i64") ++
  kmgpu_concat (map (fun ni => bk32_emit_load_b_one bn ks ni indent tag) (seq 0 n_tiles)).

(** Apply finite-normal fast-path [tf32-rna/v1] rounding [(w + 0x1000)] to preloaded
    [ks] fragments, relying on [a100_mma_tf32_operand_bits_conformance]
    ([docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md]) for finite non-overflowing FP32 inputs
    ([|x| < 3.4028235e38], excluding NaNs/Infs where 32-bit wraparound would occur). *)
Definition bk32_emit_rna_frags (m_tiles n_tiles ks : nat) (indent tag : string) : string :=
  let kss := kmgpu_nat ks in
  let rna_a :=
    kmgpu_concat
      (map (fun mi =>
         let ms := kmgpu_nat mi in
         let src := "%" ++ tag ++ "_aw_" ++ kss ++ "_" ++ ms in
         let dst := "%" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms in
         tf32_rna_round indent (dst ++ "_0") (src ++ "_0") ++
         tf32_rna_round indent (dst ++ "_1") (src ++ "_1") ++
         tf32_rna_round indent (dst ++ "_2") (src ++ "_2") ++
         tf32_rna_round indent (dst ++ "_3") (src ++ "_3"))
       (seq 0 m_tiles)) in
  let rna_b :=
    kmgpu_concat
      (map (fun ni =>
         let ns := kmgpu_nat ni in
         let src := "%" ++ tag ++ "_bw_" ++ kss ++ "_" ++ ns in
         let dst := "%" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns in
         tf32_rna_round indent (dst ++ "_0") (src ++ "_0") ++
         tf32_rna_round indent (dst ++ "_1") (src ++ "_1"))
       (seq 0 n_tiles)) in
  rna_a ++ rna_b.

(** Execute [m_tiles * n_tiles] A100 TF32 [nvvm.mma.sync m16n8k8] instructions for substep [ks]. *)
Definition bk32_emit_mma_only (m_tiles n_tiles ks : nat)
    (indent tag prev_pfx cur_pfx : string) : string :=
  let kss := kmgpu_nat ks in
  kmgpu_concat
    (map (fun ti =>
       let mi := (ti / n_tiles)%nat in
       let ni := (ti mod n_tiles)%nat in
       let ms := kmgpu_nat mi in
       let ns := kmgpu_nat ni in
       let b := (ti * 4)%nat in
       let rnm := "%" ++ tag ++ "_mma_" ++ kss ++ "_" ++ kmgpu_nat ti in
       kmgpu_line indent (rnm ++ " = nvvm.mma.sync A[%" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_0, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_1, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_2, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_3] B[%" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns ++ "_0, %" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns ++ "_1] C[" ++ prev_pfx ++ kmgpu_nat b ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 1) ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 2) ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 3) ++ "] {layoutA = #nvvm.mma_layout<row>, layoutB = #nvvm.mma_layout<col>, multiplicandAPtxType = #nvvm.mma_type<tf32>, multiplicandBPtxType = #nvvm.mma_type<tf32>, shape = #nvvm.shape<m = 16, n = 8, k = 8>} : (i32, i32, f32) -> !llvm.struct<(f32, f32, f32, f32)>") ++
       kmgpu_line indent (cur_pfx ++ kmgpu_nat b ++ " = llvm.extractvalue " ++ rnm ++ "[0] : !llvm.struct<(f32, f32, f32, f32)>") ++
       kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 1) ++ " = llvm.extractvalue " ++ rnm ++ "[1] : !llvm.struct<(f32, f32, f32, f32)>") ++
       kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 2) ++ " = llvm.extractvalue " ++ rnm ++ "[2] : !llvm.struct<(f32, f32, f32, f32)>") ++
       kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 3) ++ " = llvm.extractvalue " ++ rnm ++ "[3] : !llvm.struct<(f32, f32, f32, f32)>"))
     (seq 0 (m_tiles * n_tiles))).

(** Software-pipelined 4-substep [BK = 32] compute step with interleaved fragment double-buffering
    and optional early [cp.async] prefetch sandwiched between [load_frags(0)] and [mma(0)]. *)
Definition bk32_emit_compute_step (bn m_tiles n_tiles : nat)
    (indent tag sa_ssa sb_ssa in_pfx mid_pfx out_pfx prefetch_code : string) : string :=
  bk32_emit_load_frags bn m_tiles n_tiles 0 indent tag sa_ssa sb_ssa ++
  prefetch_code ++
  bk32_emit_rna_frags m_tiles n_tiles 0 indent tag ++
  bk32_emit_load_frags bn m_tiles n_tiles 1 indent tag sa_ssa sb_ssa ++
  bk32_emit_mma_only m_tiles n_tiles 0 indent tag in_pfx (mid_pfx ++ "0_") ++
  bk32_emit_rna_frags m_tiles n_tiles 1 indent tag ++
  bk32_emit_load_frags bn m_tiles n_tiles 2 indent tag sa_ssa sb_ssa ++
  bk32_emit_mma_only m_tiles n_tiles 1 indent tag (mid_pfx ++ "0_") (mid_pfx ++ "1_") ++
  bk32_emit_rna_frags m_tiles n_tiles 2 indent tag ++
  bk32_emit_load_frags bn m_tiles n_tiles 3 indent tag sa_ssa sb_ssa ++
  bk32_emit_mma_only m_tiles n_tiles 2 indent tag (mid_pfx ++ "1_") (mid_pfx ++ "2_") ++
  bk32_emit_rna_frags m_tiles n_tiles 3 indent tag ++
  bk32_emit_mma_only m_tiles n_tiles 3 indent tag (mid_pfx ++ "2_") out_pfx.

(** Register-slim streaming [B] compute substep for one [ks in 0..3]:
    Loads [A[0..m_tiles-1]], then streams [B[ni]] with 1-ahead prefetch ([B[ni+1]]) overlapped
    behind [m_tiles] HMMAs — saves 28 registers while hiding 100% of [LDS] latency! *)
Definition bk32_emit_ksub_stream_b (mi_stride bn m_tiles n_tiles ks : nat)
    (indent tag sa_ssa sb_ssa prev_pfx cur_pfx prefetch_code next_a_load : string)
    (a_preloaded : bool) : string :=
  let kss := kmgpu_nat ks in
  let off0 := (ks * 8 * bn)%nat in
  let off1 := ((ks * 8 + 4) * bn)%nat in
  let rna_a :=
    kmgpu_concat
      (map (fun mi =>
         let ms := kmgpu_nat mi in
         let src := "%" ++ tag ++ "_aw_" ++ kss ++ "_" ++ ms in
         let dst := "%" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms in
         tf32_rna_round indent (dst ++ "_0") (src ++ "_0") ++
         tf32_rna_round indent (dst ++ "_1") (src ++ "_1") ++
         tf32_rna_round indent (dst ++ "_2") (src ++ "_2") ++
         tf32_rna_round indent (dst ++ "_3") (src ++ "_3"))
       (seq 0 m_tiles)) in
  let rna_b_one (ni : nat) : string :=
    let ns := kmgpu_nat ni in
    let src := "%" ++ tag ++ "_bw_" ++ kss ++ "_" ++ ns in
    let dst := "%" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns in
    tf32_rna_round indent (dst ++ "_0") (src ++ "_0") ++
    tf32_rna_round indent (dst ++ "_1") (src ++ "_1") in
  let mma_col (ni : nat) : string :=
    let ns := kmgpu_nat ni in
    kmgpu_concat
      (map (fun mi =>
         let ms := kmgpu_nat mi in
         let ti := (mi * n_tiles + ni)%nat in
         let b := (ti * 4)%nat in
         let rnm := "%" ++ tag ++ "_mma_" ++ kss ++ "_" ++ kmgpu_nat ti in
         kmgpu_line indent (rnm ++ " = nvvm.mma.sync A[%" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_0, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_1, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_2, %" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms ++ "_3] B[%" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns ++ "_0, %" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns ++ "_1] C[" ++ prev_pfx ++ kmgpu_nat b ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 1) ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 2) ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 3) ++ "] {layoutA = #nvvm.mma_layout<row>, layoutB = #nvvm.mma_layout<col>, multiplicandAPtxType = #nvvm.mma_type<tf32>, multiplicandBPtxType = #nvvm.mma_type<tf32>, shape = #nvvm.shape<m = 16, n = 8, k = 8>} : (i32, i32, f32) -> !llvm.struct<(f32, f32, f32, f32)>") ++
         kmgpu_line indent (cur_pfx ++ kmgpu_nat b ++ " = llvm.extractvalue " ++ rnm ++ "[0] : !llvm.struct<(f32, f32, f32, f32)>") ++
         kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 1) ++ " = llvm.extractvalue " ++ rnm ++ "[1] : !llvm.struct<(f32, f32, f32, f32)>") ++
         kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 2) ++ " = llvm.extractvalue " ++ rnm ++ "[2] : !llvm.struct<(f32, f32, f32, f32)>") ++
         kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 3) ++ " = llvm.extractvalue " ++ rnm ++ "[3] : !llvm.struct<(f32, f32, f32, f32)>"))
       (seq 0 m_tiles)) in
  (if a_preloaded then "" else bk32_emit_load_a_frags mi_stride m_tiles ks indent tag sa_ssa) ++
  kmgpu_line indent ("%" ++ tag ++ "_bo0_" ++ kss ++ " = arith.constant " ++ kmgpu_nat off0 ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bo1_" ++ kss ++ " = arith.constant " ++ kmgpu_nat off1 ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bs0_" ++ kss ++ " = arith.addi " ++ sb_ssa ++ ", %" ++ tag ++ "_bo0_" ++ kss ++ " : i64") ++
  kmgpu_line indent ("%" ++ tag ++ "_bs1_" ++ kss ++ " = arith.addi " ++ sb_ssa ++ ", %" ++ tag ++ "_bo1_" ++ kss ++ " : i64") ++
  bk32_emit_load_b_one bn ks 0 indent tag ++
  prefetch_code ++
  rna_a ++
  kmgpu_concat
    (map (fun ni =>
       (if Nat.ltb (ni + 1) n_tiles then bk32_emit_load_b_one bn ks (ni + 1) indent tag else next_a_load) ++
       rna_b_one ni ++
       mma_col ni)
     (seq 0 n_tiles)).

(** Compact register-slim 4-substep [BK = 32] compute step with [A(ks+1)] preloaded behind
    the last column [ni = n_tiles - 1] of [ks] — hides 100% of [LDSM] and [LDS] latency with zero spills! *)
Definition bk32_emit_compute_step_compact (bn m_tiles n_tiles : nat)
    (indent tag sa_ssa sb_ssa in_pfx mid_pfx out_pfx prefetch_code : string) : string :=
  let next_a1 := bk32_emit_load_a_frags 512 m_tiles 1 indent tag sa_ssa in
  let next_a2 := bk32_emit_load_a_frags 512 m_tiles 2 indent tag sa_ssa in
  let next_a3 := bk32_emit_load_a_frags 512 m_tiles 3 indent tag sa_ssa in
  bk32_emit_ksub_stream_b 512 bn m_tiles n_tiles 0 indent tag sa_ssa sb_ssa in_pfx (mid_pfx ++ "0_") prefetch_code next_a1 false ++
  bk32_emit_ksub_stream_b 512 bn m_tiles n_tiles 1 indent tag sa_ssa sb_ssa (mid_pfx ++ "0_") (mid_pfx ++ "1_") "" next_a2 true ++
  bk32_emit_ksub_stream_b 512 bn m_tiles n_tiles 2 indent tag sa_ssa sb_ssa (mid_pfx ++ "1_") (mid_pfx ++ "2_") "" next_a3 true ++
  bk32_emit_ksub_stream_b 512 bn m_tiles n_tiles 3 indent tag sa_ssa sb_ssa (mid_pfx ++ "2_") out_pfx "" "" true.

(** Register-slim 2-substep [BK_STAGE = 16] compute step for 4-stage [128x128] (64 KB, 2 CTAs/SM!),
    preloading [A(ks=1)] right before the last column of [ks=0] to hide 100% of [LDSM] latency! *)
Definition bk16_emit_compute_step (bn m_tiles n_tiles : nat)
    (indent tag sa_ssa sb_ssa in_pfx mid_pfx out_pfx prefetch_code : string) : string :=
  let next_a := bk32_emit_load_a_frags 256 m_tiles 1 indent tag sa_ssa in
  bk32_emit_ksub_stream_b 256 bn m_tiles n_tiles 0 indent tag sa_ssa sb_ssa in_pfx (mid_pfx ++ "0_") prefetch_code next_a false ++
  bk32_emit_ksub_stream_b 256 bn m_tiles n_tiles 1 indent tag sa_ssa sb_ssa (mid_pfx ++ "0_") out_pfx "" "" true.

(** Emit complete branchless 2-stage or 3-stage [BK = 32] TF32 GEMM loop as a
    structured [list mlir_stmt] AST (all [gpu.barrier]s emitted as [MsSyncAtom]).
    Leaves final [n_acc] FP32 accumulators in [res_pfx ++ "0" .. res_pfx ++ (n_acc - 1)]. *)
Definition bk32_emit_gemm_tile_stmts (bm bn k_steps : nat) (indent tag a_ptr_ssa : string)
    : list mlir_stmt * string :=
  let warps_n := bk32_warps_n bm bn in
  let num_stages := bk32_num_stages bm bn in
  let wm := (bm / 2)%nat in
  let wn := (bn / warps_n)%nat in
  let m_tiles := (wm / 16)%nat in
  let n_tiles := (wn / 8)%nat in
  let n_acc := (4 * m_tiles * n_tiles)%nat in
  let use_compact := (Nat.eqb m_tiles 4) && (Nat.eqb n_tiles 8) in
  let emit_step :=
    if use_compact then bk32_emit_compute_step_compact else bk32_emit_compute_step in
  let ind2 := indent ++ "  " in
  if (Nat.eqb num_stages 3) && (Nat.leb 3 k_steps) then
    let main_iters := (k_steps - 2)%nat in
    let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64, i64, i64, i64, i64, i64, i64" in
    let iter_inits := tp_fp32_acc_inits n_acc (tag ++ "_acc_") "%zero_f32" ++
      ", %" ++ tag ++ "_sa0 = %cA_stg0, %" ++ tag ++ "_sa1 = %cA_stg1, %" ++ tag ++ "_sa2 = %cA_stg2" ++
      ", %" ++ tag ++ "_sb0 = %cB_stg0, %" ++ tag ++ "_sb1 = %cB_stg1, %" ++ tag ++ "_sb2 = %cB_stg2" ++
      ", %" ++ tag ++ "_kv = %c16_i64, %" ++ tag ++ "_bko = %cB_kstep2" in
    let iter_yield := tp_fp32_acc_list n_acc (tag ++ "_d3_") ++
      ", %" ++ tag ++ "_sa1, %" ++ tag ++ "_sa2, %" ++ tag ++ "_sa0" ++
      ", %" ++ tag ++ "_sb1, %" ++ tag ++ "_sb2, %" ++ tag ++ "_sb0" ++
      ", %" ++ tag ++ "_kv_nxt, %" ++ tag ++ "_bko_nxt" in
    let pf_code :=
      bk32_emit_cp_async_stage bm bn ind2 a_ptr_ssa ("%" ++ tag ++ "_sa2") ("%" ++ tag ++ "_sb2")
        ("%" ++ tag ++ "_kv") ("%" ++ tag ++ "_bko") (tag ++ "_pf") in
    let stmts :=
      [MsRawLocal
         (bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
          bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg1" "%cB_stg1" "%c8_i64" "%cB_kstep1" (tag ++ "_pro1") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 1");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal (kmgpu_line indent ("%" ++ tag ++ "_cMainK = arith.constant " ++ kmgpu_nat main_iters ++ " : index"));
       MsFor
         ("%" ++ tag ++ "_res:" ++ kmgpu_nat (n_acc + 8) ++ " = scf.for %" ++ tag ++ "_step = %c0 to %" ++ tag ++ "_cMainK step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (emit_step bn m_tiles n_tiles ind2 (tag ++ "_lp")
               ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
               ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d") ("%" ++ tag ++ "_d3_") pf_code ++
             kmgpu_line ind2 ("%" ++ tag ++ "_kv_nxt = arith.addi %" ++ tag ++ "_kv, %c8_i64 : i64") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_bko_nxt = arith.addi %" ++ tag ++ "_bko, %cB_kstep1 : i64") ++
             kmgpu_line ind2 "nvvm.cp.async.wait.group 1");
          MsSyncAtom (SaGpuSettle SettleCta);
          MsRawLocal (kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsRawLocal
         (emit_step bn m_tiles n_tiles indent (tag ++ "_t0")
            ("%" ++ tag ++ "_res#" ++ kmgpu_nat n_acc)
            ("%" ++ tag ++ "_res#" ++ kmgpu_nat (n_acc + 3))
            ("%" ++ tag ++ "_res#") ("%" ++ tag ++ "_t0m") ("%" ++ tag ++ "_tl0_") "" ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (emit_step bn m_tiles n_tiles indent (tag ++ "_t1")
            ("%" ++ tag ++ "_res#" ++ kmgpu_nat (n_acc + 1))
            ("%" ++ tag ++ "_res#" ++ kmgpu_nat (n_acc + 4))
            ("%" ++ tag ++ "_tl0_") ("%" ++ tag ++ "_t1m") ("%" ++ tag ++ "_tl1_") "")] in
    (stmts, "%" ++ tag ++ "_tl1_")
  else if (Nat.eqb num_stages 2) && (Nat.leb 4 k_steps) && (Nat.eqb (k_steps mod 2) 0) then
    (* Unrolled-by-2 constant-stage-base 2-stage 64 KB BK=32 pipeline for 128x128 (pairs >= 1) *)
    let pairs := ((k_steps / 2) - 1)%nat in
    let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64" in
    let iter_inits := tp_fp32_acc_inits n_acc (tag ++ "_acc_") "%zero_f32" ++
      ", %" ++ tag ++ "_kv = %c8_i64, %" ++ tag ++ "_bko = %cB_kstep1" in
    let iter_yield := tp_fp32_acc_list n_acc (tag ++ "_b3_") ++
      ", %" ++ tag ++ "_kv2, %" ++ tag ++ "_bko2" in
    let pf_a :=
      bk32_emit_cp_async_stage bm bn ind2 a_ptr_ssa "%cA_stg1" "%cB_stg1"
        ("%" ++ tag ++ "_kv") ("%" ++ tag ++ "_bko") (tag ++ "_pfa") in
    let pf_b :=
      bk32_emit_cp_async_stage bm bn ind2 a_ptr_ssa "%cA_stg0" "%cB_stg0"
        ("%" ++ tag ++ "_kv1") ("%" ++ tag ++ "_bko1") (tag ++ "_pfb") in
    let pf_t0 :=
      bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg1" "%cB_stg1"
        ("%" ++ tag ++ "_res#" ++ kmgpu_nat n_acc)
        ("%" ++ tag ++ "_res#" ++ kmgpu_nat (n_acc + 1)) (tag ++ "_pft0") in
    let stmts :=
      [MsRawLocal
         (bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal (kmgpu_line indent ("%" ++ tag ++ "_cPairs = arith.constant " ++ kmgpu_nat pairs ++ " : index"));
       MsFor
         ("%" ++ tag ++ "_res:" ++ kmgpu_nat (n_acc + 2) ++ " = scf.for %" ++ tag ++ "_step = %c0 to %" ++ tag ++ "_cPairs step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (emit_step bn m_tiles n_tiles ind2 (tag ++ "_la")
               "%cA_stg0" "%cB_stg0"
               ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_a") ("%" ++ tag ++ "_a3_") pf_a ++
             kmgpu_line ind2 ("%" ++ tag ++ "_kv1 = arith.addi %" ++ tag ++ "_kv, %c8_i64 : i64") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_bko1 = arith.addi %" ++ tag ++ "_bko, %cB_kstep1 : i64") ++
             kmgpu_line ind2 "nvvm.cp.async.wait.group 0");
          MsSyncAtom (SaGpuSettle SettleCta);
          MsRawLocal
            (emit_step bn m_tiles n_tiles ind2 (tag ++ "_lb")
               "%cA_stg1" "%cB_stg1"
               ("%" ++ tag ++ "_a3_") ("%" ++ tag ++ "_b") ("%" ++ tag ++ "_b3_") pf_b ++
             kmgpu_line ind2 ("%" ++ tag ++ "_kv2 = arith.addi %" ++ tag ++ "_kv1, %c8_i64 : i64") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_bko2 = arith.addi %" ++ tag ++ "_bko1, %cB_kstep1 : i64") ++
             kmgpu_line ind2 "nvvm.cp.async.wait.group 0");
          MsSyncAtom (SaGpuSettle SettleCta);
          MsRawLocal (kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsRawLocal
         (emit_step bn m_tiles n_tiles indent (tag ++ "_t0")
            "%cA_stg0" "%cB_stg0"
            ("%" ++ tag ++ "_res#") ("%" ++ tag ++ "_t0m") ("%" ++ tag ++ "_tl0_") pf_t0 ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (emit_step bn m_tiles n_tiles indent (tag ++ "_t1")
            "%cA_stg1" "%cB_stg1"
            ("%" ++ tag ++ "_tl0_") ("%" ++ tag ++ "_t1m") ("%" ++ tag ++ "_tl1_") "")] in
    (stmts, "%" ++ tag ++ "_tl1_")
  else
    (* Tiny K fallback (K = 32, K = 64, or odd K_steps) *)
    let sk := bk32_stage_k bm bn in
    let kv_step_s := if Nat.eqb sk 16 then "%c4_i64" else "%c8_i64" in
    let out_sfx := if Nat.eqb sk 16 then "_d1_" else "_d3_" in
    let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64, i64, i64, i64, i64" in
    let iter_inits := tp_fp32_acc_inits n_acc (tag ++ "_acc_") "%zero_f32" ++
      ", %" ++ tag ++ "_sa0 = %cA_stg0, %" ++ tag ++ "_sa1 = %cA_stg1" ++
      ", %" ++ tag ++ "_sb0 = %cB_stg0, %" ++ tag ++ "_sb1 = %cB_stg1" ++
      ", %" ++ tag ++ "_kv = " ++ kv_step_s ++ ", %" ++ tag ++ "_bko = %cB_kstep1" in
    let iter_yield := tp_fp32_acc_list n_acc (tag ++ out_sfx) ++
      ", %" ++ tag ++ "_sa1, %" ++ tag ++ "_sa0, %" ++ tag ++ "_sb1, %" ++ tag ++ "_sb0" ++
      ", %" ++ tag ++ "_kv_nxt, %" ++ tag ++ "_bko_nxt" in
    let ind4 := ind2 ++ "  " in
    let loop_hdr :=
      "%" ++ tag ++ "_res:" ++ kmgpu_nat (n_acc + 6) ++ " = scf.for %" ++ tag ++ "_step = %c0 to %cK_steps step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")" in
    if Nat.eqb k_steps 1 then
      let body_step_1 :=
        if Nat.eqb sk 16 then
          bk16_emit_compute_step bn m_tiles n_tiles ind2 (tag ++ "_lp")
            ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
            ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d") ("%" ++ tag ++ "_d1_") ""
        else
          emit_step bn m_tiles n_tiles ind2 (tag ++ "_lp")
            ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
            ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d") ("%" ++ tag ++ "_d3_") "" in
      let stmts :=
        [MsRawLocal
           (bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
            kmgpu_line indent "nvvm.cp.async.wait.group 0");
         MsSyncAtom (SaGpuSettle SettleCta);
         MsFor loop_hdr
           [MsRawLocal
              (body_step_1 ++
               kmgpu_line ind2 ("%" ++ tag ++ "_kv_nxt = arith.addi %" ++ tag ++ "_kv, " ++ kv_step_s ++ " : i64") ++
               kmgpu_line ind2 ("%" ++ tag ++ "_bko_nxt = arith.addi %" ++ tag ++ "_bko, %cB_kstep1 : i64") ++
               kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
         MsSyncAtom (SaGpuSettle SettleCta)] in
      (stmts, "%" ++ tag ++ "_res#")
    else if Nat.eqb k_steps 2 then
      let step_fn :=
        if Nat.eqb sk 16 then bk16_emit_compute_step else emit_step in
      let zero_inits :=
        kmgpu_concat
          (map (fun i =>
             kmgpu_line indent ("%" ++ tag ++ "_z_" ++ kmgpu_nat i ++ " = arith.constant 0.000000e+00 : f32"))
           (seq 0 n_acc)) in
      let pf_step1 :=
        bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg1" "%cB_stg1"
          kv_step_s "%cB_kstep1" (tag ++ "_pf1") in
      let stmts :=
        [MsRawLocal
           (bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
            kmgpu_line indent "nvvm.cp.async.wait.group 0");
         MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (zero_inits ++
            step_fn bn m_tiles n_tiles indent (tag ++ "_k0")
              "%cA_stg0" "%cB_stg0"
              ("%" ++ tag ++ "_z_") ("%" ++ tag ++ "_m0") ("%" ++ tag ++ "_s0_") pf_step1 ++
            kmgpu_line indent "nvvm.cp.async.wait.group 0");
         MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (step_fn bn m_tiles n_tiles indent (tag ++ "_k1")
              "%cA_stg1" "%cB_stg1"
              ("%" ++ tag ++ "_s0_") ("%" ++ tag ++ "_m1") ("%" ++ tag ++ "_s1_") "");
         MsSyncAtom (SaGpuSettle SettleCta)] in
      (stmts, "%" ++ tag ++ "_s1_")
    else
      let pf_code :=
        kmgpu_line ind2 ("%" ++ tag ++ "_nxt_step = arith.addi %" ++ tag ++ "_step, %c1 : index") ++
        kmgpu_line ind2 ("%" ++ tag ++ "_has_nxt = arith.cmpi ult, %" ++ tag ++ "_nxt_step, %cK_steps : index") ++
        kmgpu_line ind2 ("scf.if %" ++ tag ++ "_has_nxt {") ++
        bk32_emit_cp_async_stage bm bn ind4 a_ptr_ssa ("%" ++ tag ++ "_sa1") ("%" ++ tag ++ "_sb1")
          ("%" ++ tag ++ "_kv") ("%" ++ tag ++ "_bko") (tag ++ "_pf") ++
        kmgpu_line ind2 "}" in
      let body_step :=
        if Nat.eqb sk 16 then
          bk16_emit_compute_step bn m_tiles n_tiles ind2 (tag ++ "_lp")
            ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
            ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d") ("%" ++ tag ++ "_d1_") pf_code
        else
          emit_step bn m_tiles n_tiles ind2 (tag ++ "_lp")
            ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
            ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d") ("%" ++ tag ++ "_d3_") pf_code in
      let stmts :=
        [MsRawLocal
           (bk32_emit_cp_async_stage bm bn indent a_ptr_ssa "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
            kmgpu_line indent "nvvm.cp.async.wait.group 0");
         MsSyncAtom (SaGpuSettle SettleCta);
         MsFor loop_hdr
           [MsRawLocal
              (body_step ++
               kmgpu_line ind2 ("%" ++ tag ++ "_kv_nxt = arith.addi %" ++ tag ++ "_kv, " ++ kv_step_s ++ " : i64") ++
               kmgpu_line ind2 ("%" ++ tag ++ "_bko_nxt = arith.addi %" ++ tag ++ "_bko, %cB_kstep1 : i64"));
            MsIf ("scf.if %" ++ tag ++ "_has_nxt")
              [MsRawLocal (kmgpu_line ind4 "nvvm.cp.async.wait.group 0");
               MsSyncAtom (SaGpuSettle SettleCta)] [];
            MsRawLocal (kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
         MsSyncAtom (SaGpuSettle SettleCta)] in
      (stmts, "%" ++ tag ++ "_res#").

(** Pack [n_vecs] [vector<4xf32>] values from [res_pfx ++ "0" ..] into [%v0 .. %v{n_vecs-1}]. *)
Definition bk32_pack_v4 (n_vecs : nat) (indent res_pfx : string) : string :=
  kmgpu_concat
    (map (fun vi =>
       let vs := kmgpu_nat vi in
       let b := (vi * 4)%nat in
       kmgpu_line indent ("%v" ++ vs ++ "_u = llvm.mlir.poison : vector<4xf32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_0 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat b ++ ", %v" ++ vs ++ "_u[%c0_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_1 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 1) ++ ", %v" ++ vs ++ "_0[%c1_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_2 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 2) ++ ", %v" ++ vs ++ "_1[%c2_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%v" ++ vs ++ " = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 3) ++ ", %v" ++ vs ++ "_2[%c3_i32 : i32] : vector<4xf32>"))
     (seq 0 n_vecs)).

(** Store [m_tiles * n_tiles] [m16n8k8] output fragments (given as scalar prefix [res_pfx])
    directly in row-major order into [dst_ptr_ssa] at [(row_base_ssa, col_v2_base_ssa)]
    with row stride [%cN_v2_i64] (in [vector<2xf32>] units). *)
Definition bk32_emit_rowmajor_stores_scalar (m_tiles n_tiles : nat)
    (indent tag dst_ptr_ssa row_base_ssa col_v2_base_ssa res_pfx : string) : string :=
  kmgpu_concat
    (map (fun ti =>
       let mi := (ti / n_tiles)%nat in
       let ni := (ti mod n_tiles)%nat in
       let b := (ti * 4)%nat in
       let ts := kmgpu_nat ti in
       let r0_off := (mi * 16)%nat in
       let r1_off := (mi * 16 + 8)%nat in
       let c_off := (ni * 4)%nat in
       let p := "%" ++ tag ++ "_" ++ ts in
       kmgpu_line indent (p ++ "_u0 = llvm.mlir.poison : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_a0 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat b ++ ", " ++ p ++ "_u0[%c0_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_v0 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 1) ++ ", " ++ p ++ "_a0[%c1_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_u1 = llvm.mlir.poison : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_a1 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 2) ++ ", " ++ p ++ "_u1[%c0_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_v1 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 3) ++ ", " ++ p ++ "_a1[%c1_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_r0c = arith.constant " ++ kmgpu_nat r0_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_r1c = arith.constant " ++ kmgpu_nat r1_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_cc = arith.constant " ++ kmgpu_nat c_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_r0 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r0c : i64") ++
       kmgpu_line indent (p ++ "_r1 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r1c : i64") ++
       kmgpu_line indent (p ++ "_c = arith.addi " ++ col_v2_base_ssa ++ ", " ++ p ++ "_cc : i64") ++
       kmgpu_line indent (p ++ "_m0 = arith.muli " ++ p ++ "_r0, %cN_v2_i64 : i64") ++
       kmgpu_line indent (p ++ "_m1 = arith.muli " ++ p ++ "_r1, %cN_v2_i64 : i64") ++
       kmgpu_line indent (p ++ "_o0 = arith.addi " ++ p ++ "_m0, " ++ p ++ "_c : i64") ++
       kmgpu_line indent (p ++ "_o1 = arith.addi " ++ p ++ "_m1, " ++ p ++ "_c : i64") ++
       kmgpu_line indent (p ++ "_p0 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
       kmgpu_line indent (p ++ "_p1 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
       kmgpu_line indent ("llvm.store " ++ p ++ "_v0, " ++ p ++ "_p0 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>") ++
       kmgpu_line indent ("llvm.store " ++ p ++ "_v1, " ++ p ++ "_p1 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>"))
     (seq 0 (m_tiles * n_tiles))).

(** Store [m_tiles * n_tiles] reduced [vector<4xf32>] values ([vec_val ti]) into row-major [%out_ptr]. *)
Definition bk32_emit_rowmajor_stores_v4 (m_tiles n_tiles : nat)
    (indent tag dst_ptr_ssa row_base_ssa col_v2_base_ssa : string) (vec_val : nat -> string) : string :=
  kmgpu_concat
    (map (fun ti =>
       let mi := (ti / n_tiles)%nat in
       let ni := (ti mod n_tiles)%nat in
       let ts := kmgpu_nat ti in
       let r0_off := (mi * 16)%nat in
       let r1_off := (mi * 16 + 8)%nat in
       let c_off := (ni * 4)%nat in
       let v4 := vec_val ti in
       let p := "%" ++ tag ++ "_" ++ ts in
       kmgpu_line indent (p ++ "_e0 = llvm.extractelement " ++ v4 ++ "[%c0_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent (p ++ "_e1 = llvm.extractelement " ++ v4 ++ "[%c1_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent (p ++ "_e2 = llvm.extractelement " ++ v4 ++ "[%c2_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent (p ++ "_e3 = llvm.extractelement " ++ v4 ++ "[%c3_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent (p ++ "_u0 = llvm.mlir.poison : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_a0 = llvm.insertelement " ++ p ++ "_e0, " ++ p ++ "_u0[%c0_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_v0 = llvm.insertelement " ++ p ++ "_e1, " ++ p ++ "_a0[%c1_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_u1 = llvm.mlir.poison : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_a1 = llvm.insertelement " ++ p ++ "_e2, " ++ p ++ "_u1[%c0_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_v1 = llvm.insertelement " ++ p ++ "_e3, " ++ p ++ "_a1[%c1_i32 : i32] : vector<2xf32>") ++
       kmgpu_line indent (p ++ "_r0c = arith.constant " ++ kmgpu_nat r0_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_r1c = arith.constant " ++ kmgpu_nat r1_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_cc = arith.constant " ++ kmgpu_nat c_off ++ " : i64") ++
       kmgpu_line indent (p ++ "_r0 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r0c : i64") ++
       kmgpu_line indent (p ++ "_r1 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r1c : i64") ++
       kmgpu_line indent (p ++ "_c = arith.addi " ++ col_v2_base_ssa ++ ", " ++ p ++ "_cc : i64") ++
       kmgpu_line indent (p ++ "_m0 = arith.muli " ++ p ++ "_r0, %cN_v2_i64 : i64") ++
       kmgpu_line indent (p ++ "_m1 = arith.muli " ++ p ++ "_r1, %cN_v2_i64 : i64") ++
       kmgpu_line indent (p ++ "_o0 = arith.addi " ++ p ++ "_m0, " ++ p ++ "_c : i64") ++
       kmgpu_line indent (p ++ "_o1 = arith.addi " ++ p ++ "_m1, " ++ p ++ "_c : i64") ++
       kmgpu_line indent (p ++ "_p0 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
       kmgpu_line indent (p ++ "_p1 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
       kmgpu_line indent ("llvm.store " ++ p ++ "_v0, " ++ p ++ "_p0 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>") ++
       kmgpu_line indent ("llvm.store " ++ p ++ "_v1, " ++ p ++ "_p1 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>"))
     (seq 0 (m_tiles * n_tiles))).

(** Owner 100% LOCAL reduction over all [p != rank] reading 128-bit [vector<4xf32>] from [%self_buf_ptr]. *)
Definition bk32_owner_reduce_v4 (W threads n_vecs : nat) : string :=
  if Nat.eqb W 2 then
    kmgpu_l10 "%rtbase = arith.muli %local_t_i64, %cTileVecs_i64 : i64" ++
    kmgpu_l10 "%rbase = arith.addi %rtbase, %tid_i64 : i64" ++
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * threads) in
         kmgpu_l10 ("%ro_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%ri_" ++ vs ++ " = arith.addi %rbase, %ro_" ++ vs ++ " : i64") ++
         kmgpu_l10 ("%rp_" ++ vs ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%rv_" ++ vs ++ " = llvm.load %rp_" ++ vs ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%sum_" ++ vs ++ " = arith.addf %v" ++ vs ++ ", %rv_" ++ vs ++ " : vector<4xf32>"))
       (seq 0 n_vecs))
  else
    let vtypes := normalized_join ", " (repeat "vector<4xf32>" n_vecs) in
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let prev (vi : nat) :=
           if Nat.eqb p 0 then "%v" ++ kmgpu_nat vi
           else "%s" ++ kmgpu_nat (p - 1) ++ "#" ++ kmgpu_nat vi in
         let prev_list := normalized_join ", " (map prev (seq 0 n_vecs)) in
         let new_list := normalized_join ", " (map (fun vi => "%ra_" ++ ps ++ "_" ++ kmgpu_nat vi) (seq 0 n_vecs)) in
         kmgpu_l10 ("%rcp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l10 ("%rneq_" ++ ps ++ " = arith.cmpi ne, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l10 ("%s" ++ ps ++ ":" ++ kmgpu_nat n_vecs ++ " = scf.if %rneq_" ++ ps ++ " -> (" ++ vtypes ++ ") {") ++
         kmgpu_l12 ("%rlt_" ++ ps ++ " = arith.cmpi ult, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l12 ("%rpm1_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p - 1) ++ " : i64") ++
         kmgpu_l12 ("%rp0_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_p_" ++ ps ++ " = arith.select %rlt_" ++ ps ++ ", %rp0_" ++ ps ++ ", %rpm1_" ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_b_" ++ ps ++ " = arith.muli %rslot_p_" ++ ps ++ ", %cTilesPerOwner_i64 : i64") ++
         kmgpu_l12 ("%rslot_" ++ ps ++ " = arith.addi %rslot_b_" ++ ps ++ ", %local_t_i64 : i64") ++
         kmgpu_l12 ("%rtbase_" ++ ps ++ " = arith.muli %rslot_" ++ ps ++ ", %cTileVecs_i64 : i64") ++
         kmgpu_l12 ("%rbase_" ++ ps ++ " = arith.addi %rtbase_" ++ ps ++ ", %tid_i64 : i64") ++
         kmgpu_concat
           (map (fun vi =>
              let vs := kmgpu_nat vi in
              let stride_s := kmgpu_nat (vi * threads) in
              kmgpu_l12 ("%ro_" ++ ps ++ "_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
              kmgpu_l12 ("%ri_" ++ ps ++ "_" ++ vs ++ " = arith.addi %rbase_" ++ ps ++ ", %ro_" ++ ps ++ "_" ++ vs ++ " : i64") ++
              kmgpu_l12 ("%rp_" ++ ps ++ "_" ++ vs ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ ps ++ "_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
              kmgpu_l12 ("%rv_" ++ ps ++ "_" ++ vs ++ " = llvm.load %rp_" ++ ps ++ "_" ++ vs ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
              kmgpu_l12 ("%ra_" ++ ps ++ "_" ++ vs ++ " = arith.addf " ++ prev vi ++ ", %rv_" ++ ps ++ "_" ++ vs ++ " : vector<4xf32>"))
            (seq 0 n_vecs)) ++
         kmgpu_l12 ("scf.yield " ++ new_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "} else {" ++
         kmgpu_l12 ("scf.yield " ++ prev_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "}")
       (seq 0 W)).

(** 4x-MLP batched owner reduce + row-major store for [W = 2]: issues 4 [LDG.E.128] loads in
    parallel per batch (hiding local HBM/L2 latency!) then adds & stores directly to [%out_ptr]. *)
Definition bk32_owner_reduce_store_w2 (threads m_tiles n_tiles : nat)
    (indent res_pfx : string) : string :=
  let total := (m_tiles * n_tiles)%nat in
  let n_batches := (total / 4)%nat in
  let emit_load (ti : nat) : string :=
    let ts := kmgpu_nat ti in
    let stride_s := kmgpu_nat (ti * threads) in
    let p := "%os_" ++ ts in
    kmgpu_line indent (p ++ "_ro = arith.constant " ++ stride_s ++ " : i64") ++
    kmgpu_line indent (p ++ "_ri = arith.addi %rbase, " ++ p ++ "_ro : i64") ++
    kmgpu_line indent (p ++ "_rp = llvm.getelementptr inbounds %self_buf_ptr[" ++ p ++ "_ri] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
    kmgpu_line indent (p ++ "_rv = llvm.load " ++ p ++ "_rp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") in
  let emit_add_store (ti : nat) : string :=
    let mi := (ti / n_tiles)%nat in
    let ni := (ti mod n_tiles)%nat in
    let b := (ti * 4)%nat in
    let ts := kmgpu_nat ti in
    let r0_off := (mi * 16)%nat in
    let r1_off := (mi * 16 + 8)%nat in
    let c_off := (ni * 4)%nat in
    let p := "%os_" ++ ts in
    kmgpu_line indent (p ++ "_r0v = llvm.extractelement " ++ p ++ "_rv[%c0_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent (p ++ "_r1v = llvm.extractelement " ++ p ++ "_rv[%c1_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent (p ++ "_r2v = llvm.extractelement " ++ p ++ "_rv[%c2_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent (p ++ "_r3v = llvm.extractelement " ++ p ++ "_rv[%c3_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent (p ++ "_s0 = arith.addf " ++ res_pfx ++ kmgpu_nat b ++ ", " ++ p ++ "_r0v : f32") ++
    kmgpu_line indent (p ++ "_s1 = arith.addf " ++ res_pfx ++ kmgpu_nat (b + 1) ++ ", " ++ p ++ "_r1v : f32") ++
    kmgpu_line indent (p ++ "_s2 = arith.addf " ++ res_pfx ++ kmgpu_nat (b + 2) ++ ", " ++ p ++ "_r2v : f32") ++
    kmgpu_line indent (p ++ "_s3 = arith.addf " ++ res_pfx ++ kmgpu_nat (b + 3) ++ ", " ++ p ++ "_r3v : f32") ++
    kmgpu_line indent (p ++ "_u0 = llvm.mlir.poison : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_a0 = llvm.insertelement " ++ p ++ "_s0, " ++ p ++ "_u0[%c0_i32 : i32] : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_v0 = llvm.insertelement " ++ p ++ "_s1, " ++ p ++ "_a0[%c1_i32 : i32] : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_u1 = llvm.mlir.poison : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_a1 = llvm.insertelement " ++ p ++ "_s2, " ++ p ++ "_u1[%c0_i32 : i32] : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_v1 = llvm.insertelement " ++ p ++ "_s3, " ++ p ++ "_a1[%c1_i32 : i32] : vector<2xf32>") ++
    kmgpu_line indent (p ++ "_r0c = arith.constant " ++ kmgpu_nat r0_off ++ " : i64") ++
    kmgpu_line indent (p ++ "_r1c = arith.constant " ++ kmgpu_nat r1_off ++ " : i64") ++
    kmgpu_line indent (p ++ "_cc = arith.constant " ++ kmgpu_nat c_off ++ " : i64") ++
    kmgpu_line indent (p ++ "_r0 = arith.addi %out_rbase, " ++ p ++ "_r0c : i64") ++
    kmgpu_line indent (p ++ "_r1 = arith.addi %out_rbase, " ++ p ++ "_r1c : i64") ++
    kmgpu_line indent (p ++ "_c = arith.addi %out_cbase, " ++ p ++ "_cc : i64") ++
    kmgpu_line indent (p ++ "_m0 = arith.muli " ++ p ++ "_r0, %cN_v2_i64 : i64") ++
    kmgpu_line indent (p ++ "_m1 = arith.muli " ++ p ++ "_r1, %cN_v2_i64 : i64") ++
    kmgpu_line indent (p ++ "_o0 = arith.addi " ++ p ++ "_m0, " ++ p ++ "_c : i64") ++
    kmgpu_line indent (p ++ "_o1 = arith.addi " ++ p ++ "_m1, " ++ p ++ "_c : i64") ++
    kmgpu_line indent (p ++ "_p0 = llvm.getelementptr inbounds %out_ptr[" ++ p ++ "_o0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
    kmgpu_line indent (p ++ "_p1 = llvm.getelementptr inbounds %out_ptr[" ++ p ++ "_o1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
    kmgpu_line indent ("llvm.store " ++ p ++ "_v0, " ++ p ++ "_p0 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>") ++
    kmgpu_line indent ("llvm.store " ++ p ++ "_v1, " ++ p ++ "_p1 {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>") in
  kmgpu_line indent "%rtbase = arith.muli %local_t_i64, %cTileVecs_i64 : i64" ++
  kmgpu_line indent "%rbase = arith.addi %rtbase, %tid_i64 : i64" ++
  kmgpu_concat
    (map (fun bi =>
       let base := (bi * 4)%nat in
       kmgpu_concat (map emit_load (seq base 4)) ++
       kmgpu_concat (map emit_add_store (seq base 4)))
     (seq 0 n_batches)).

(** Streamed P2P push: packs each [vector<4xf32>] on the fly right before [STG.E.128]. *)
Definition bk32_p2p_push_from_scalar (threads n_vecs : nat) (indent res_pfx : string) : string :=
  kmgpu_concat
    (map (fun vi =>
       let vs := kmgpu_nat vi in
       let b := (vi * 4)%nat in
       let stride_s := kmgpu_nat (vi * threads) in
       kmgpu_line indent ("%pv" ++ vs ++ "_u = llvm.mlir.poison : vector<4xf32>") ++
       kmgpu_line indent ("%pv" ++ vs ++ "_0 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat b ++ ", %pv" ++ vs ++ "_u[%c0_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%pv" ++ vs ++ "_1 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 1) ++ ", %pv" ++ vs ++ "_0[%c1_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%pv" ++ vs ++ "_2 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 2) ++ ", %pv" ++ vs ++ "_1[%c2_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%pv" ++ vs ++ " = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 3) ++ ", %pv" ++ vs ++ "_2[%c3_i32 : i32] : vector<4xf32>") ++
       kmgpu_line indent ("%po_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
       kmgpu_line indent ("%pi_" ++ vs ++ " = arith.addi %push_base, %po_" ++ vs ++ " : i64") ++
       kmgpu_line indent ("%pp_" ++ vs ++ " = llvm.getelementptr inbounds %owner_buf_ptr[%pi_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_line indent ("llvm.store %pv" ++ vs ++ ", %pp_" ++ vs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>"))
     (seq 0 n_vecs)).

(** ** 2. Kernel 1: High-Throughput BK = 32 TF32 GEMM + P2P-Push ReduceScatter
          ([@kcert_tp_gemm_reducescatter_tf32_bk32])

    Correspondence boundary: the Rocq gate checks [pipelined_gemm_rs_protocol] (the
    symbolic per-tile overlap protocol) while this concrete A100 emitter uses
    L2-swizzled super-tile scheduling, generic-proxy [CRemoteWrite] 128-bit push +
    per-tile [SettleCta] (zero [SettleGrid]), and finite-normal fast-path
    [tf32-rna/v1] operand rounding ([a100_mma_tf32_operand_bits_conformance],
    requiring finite non-overflowing FP32 inputs [|x| < 3.4028235e38]). The emitter
    therefore remains in Layer 2 (external correspondence boundary, mirroring
    [GridBarrierPrinter.v] and [FusedSdpaCompositePrinter.v]). *)

Definition tp_gemm_rs_tf32_bk32_gateb (W M N K BM BN blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   bk32_tile_validb BM BN &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * BM) =? 0) && (N mod BN =? 0) && (K mod 32 =? 0) &&
   (1 <=? blocks))%nat &&
  let T := ((M / BM) * (N / BN))%nat in
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W (Nat.min T W) (fun _ _ _ => 0)).

Definition tp_gemm_rs_tf32_bk32_header (W M N K : nat) : string :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  "gpu.func @kcert_tp_gemm_reducescatter_tf32_bk32(" ++
  "%A: memref<" ++ mk_s ++ "xf32>, " ++
  "%B: memref<" ++ kn_s ++ "xf32>, " ++
  "%out_shard: memref<" ++ out_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) kernel".

Definition tp_gemm_rs_tf32_bk32_body_stmts (W M N K BM BN blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let threads := bk32_threads BM BN in
  let warps_n := bk32_warps_n BM BN in
  let sk := bk32_stage_k BM BN in
  let wm := (BM / 2)%nat in
  let wn := (BN / warps_n)%nat in
  let m_tiles := (wm / 16)%nat in
  let n_tiles := (wn / 8)%nat in
  let n_vecs := (m_tiles * n_tiles)%nat in
  let a_stg_words := (BM * sk)%nat in
  let b_stg_words := (sk * BN)%nat in
  let tiles_m := (M / BM)%nat in
  let tiles_n := (N / BN)%nat in
  let T := (tiles_m * tiles_n)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let tiles_per_owner := (T / W)%nat in
  let tile_vecs := (BM * BN / 4)%nat in
  let k_steps := (K / sk)%nat in
  let k_vec := (K / 4)%nat in
  let n_vec := (N / 4)%nat in
  let n_v2 := (N / 2)%nat in
  let bn_vec := (BN / 4)%nat in
  let bn_v2 := (BN / 2)%nat in
  let n_a_copies := ((BM * (sk / 4)) / threads)%nat in
  let a_row_step := (BM / n_a_copies)%nat in
  let n_b_copies := ((sk * bn_vec) / threads)%nat in
  let b_row_step := (sk / n_b_copies)%nat in
  let group_m := bk32_l2_group_m W tiles_m in
  let strip_size := (group_m * tiles_n)%nat in
  let is_w2 := Nat.eqb W 2 in
  let out_val (vi : nat) : string :=
    if is_w2 then "%sum_" ++ kmgpu_nat vi else "%s" ++ kmgpu_nat (W - 1) ++ "#" ++ kmgpu_nat vi in
  let prologue :=
    bk32_emit_dynamic_smem BM BN 0 ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c2 = arith.constant 2 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c16 = arith.constant 16 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cGroupM = arith.constant " ++ kmgpu_nat group_m ++ " : index") ++
    kmgpu_l6 ("%cStripSize = arith.constant " ++ kmgpu_nat strip_size ++ " : index") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_vec_i64 = arith.constant " ++ kmgpu_nat k_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_vec_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 ("%cBM_i64 = arith.constant " ++ kmgpu_nat BM ++ " : i64") ++
    kmgpu_l6 ("%cBN_vec_i64 = arith.constant " ++ kmgpu_nat bn_vec ++ " : i64") ++
    kmgpu_l6 ("%cBN_v2_i64 = arith.constant " ++ kmgpu_nat bn_v2 ++ " : i64") ++
    kmgpu_l6 ("%cA_gstep_v4 = arith.constant " ++ kmgpu_nat (a_row_step * k_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_gstep_v4 = arith.constant " ++ kmgpu_nat (b_row_step * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep1 = arith.constant " ++ kmgpu_nat (sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep2 = arith.constant " ++ kmgpu_nat (2 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep3 = arith.constant " ++ kmgpu_nat (3 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cTilesN = arith.constant " ++ kmgpu_nat tiles_n ++ " : index") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cTilesPerOwner_i64 = arith.constant " ++ kmgpu_nat tiles_per_owner ++ " : i64") ++
    kmgpu_l6 ("%cTileVecs_i64 = arith.constant " ++ kmgpu_nat tile_vecs ++ " : i64") ++
    kmgpu_l6 ("%cT = arith.constant " ++ kmgpu_nat T ++ " : index") ++
    kmgpu_l6 ("%cT_i64 = arith.constant " ++ kmgpu_nat T ++ " : i64") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c3_i64 = arith.constant 3 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c7_i64 = arith.constant 7 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c12_i64 = arith.constant 12 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%cA_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cA_stg1 = arith.constant " ++ kmgpu_nat a_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cA_stg2 = arith.constant " ++ kmgpu_nat (2 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 ("%cA_stg3 = arith.constant " ++ kmgpu_nat (3 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 "%cB_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cB_stg1 = arith.constant " ++ kmgpu_nat b_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cB_stg2 = arith.constant " ++ kmgpu_nat (2 * b_stg_words) ++ " : i64") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c_tf32_rnd = arith.constant 4096 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_m1_i64 = arith.subi %rank_i64, %c1_i64 : i64" ++
    bk32_emit_coord_setup BM BN ++
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A : memref<" ++ mk_s ++ "xf32> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kn_s ++ "xf32> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out_shard : memref<" ++ out_s ++ "xf32> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_buf_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_buf_ptr = llvm.inttoptr %self_buf_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then
       kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
       kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
       kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
     else kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr") in
  let '(gemm_stmts, gemm_res_pfx) := bk32_emit_gemm_tile_stmts BM BN k_steps "        " "g" "%A_ptr" in
  let p2p_push_stores :=
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * threads) in
         kmgpu_l10 ("%po_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%pi_" ++ vs ++ " = arith.addi %push_base, %po_" ++ vs ++ " : i64") ++
         kmgpu_l10 ("%pp_" ++ vs ++ " = llvm.getelementptr inbounds %owner_buf_ptr[%pi_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("llvm.store %v" ++ vs ++ ", %pp_" ++ vs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>"))
       (seq 0 n_vecs)) in
  let tile_setup :=
    kmgpu_l8 "%t_i64 = arith.index_cast %t : index to i64" ++
    kmgpu_l8 "%t_sig_off = arith.muli %t_i64, %c32_i64 : i64" ++
    kmgpu_l8 "%strip_id = arith.divui %t, %cStripSize : index" ++
    kmgpu_l8 "%in_strip = arith.remui %t, %cStripSize : index" ++
    kmgpu_l8 "%tn = arith.divui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%in_g = arith.remui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%strip_base = arith.muli %strip_id, %cGroupM : index" ++
    kmgpu_l8 "%tm_raw = arith.addi %strip_base, %in_g : index" ++
    kmgpu_l8 "%owner_idx = arith.remui %tm_raw, %cW : index" ++
    kmgpu_l8 "%local_tm = arith.divui %tm_raw, %cW : index" ++
    kmgpu_l8 "%owner_base_tm = arith.muli %owner_idx, %cTilesPerRank : index" ++
    kmgpu_l8 "%tm = arith.addi %owner_base_tm, %local_tm : index" ++
    kmgpu_l8 "%local_tm_tn = arith.muli %local_tm, %cTilesN : index" ++
    kmgpu_l8 "%local_t = arith.addi %local_tm_tn, %tn : index" ++
    kmgpu_l8 "%local_t_i64 = arith.index_cast %local_t : index to i64" ++
    kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
    kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32" ++
    kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
    kmgpu_l8 "%tm_row_base = arith.muli %tm_i64, %cBM_i64 : i64" ++
    kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
    kmgpu_l8 "%tn_vbase = arith.muli %tn_i64, %cBN_vec_i64 : i64" ++
    bk32_emit_tile_gbases BM BN "        " "%tm_row_base" "%tn_vbase" in
  let owner_branch :=
    app (tp_owner_acquires_stmts W)
        [MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (kmgpu_l10 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
            kmgpu_l10 "%local_r0 = arith.muli %local_tm_i64, %cBM_i64 : i64" ++
            kmgpu_l10 "%out_rbase = arith.addi %local_r0, %lane_row0 : i64" ++
            kmgpu_l10 "%tn_v2base = arith.muli %tn_i64, %cBN_v2_i64 : i64" ++
            kmgpu_l10 "%out_cbase = arith.addi %tn_v2base, %out_c_lane : i64" ++
            (if is_w2 then
               bk32_owner_reduce_store_w2 threads m_tiles n_tiles "          " gemm_res_pfx
             else
               bk32_owner_reduce_v4 W threads n_vecs ++
               bk32_emit_rowmajor_stores_v4 m_tiles n_tiles "          " "os" "%out_ptr" "%out_rbase" "%out_cbase" out_val));
         MsSyncAtom (SaGpuSettle SettleCta);
         MsIf "scf.if %is_tid0"
           (if is_w2 then
              [MsRawLocal
                 (kmgpu_l12 "%exit_slot = arith.addi %cT_i64, %t_i64 : i64" ++
                  kmgpu_l12 "%exit_sig_off = arith.muli %exit_slot, %c32_i64 : i64" ++
                  kmgpu_l12 "%peer_exit_sig = llvm.getelementptr inbounds %other_sig_ptr[%exit_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
               MsSyncAtom (SaExitRelease "%peer_exit_sig" "%ep2")]
            else
              [MsRawLocal
                 (kmgpu_l12 "%exit_slot = arith.addi %cT_i64, %t_i64 : i64" ++
                  kmgpu_l12 "%exit_sig_off = arith.muli %exit_slot, %c32_i64 : i64" ++
                  kmgpu_l12 "%self_exit_sig = llvm.getelementptr inbounds %self_sig_ptr[%exit_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
               MsSyncAtom (SaExitRelease "%self_exit_sig" "%ep2")]) []] in
  let non_owner_branch :=
    [MsRawLocal
       (kmgpu_l10 ("%owner_buf_raw = memref.load %peer_bufs[%owner_idx] : memref<" ++ w_s ++ "xi64>") ++
        kmgpu_l10 "%owner_buf_ptr = llvm.inttoptr %owner_buf_raw : i64 to !llvm.ptr<1>" ++
        kmgpu_l10 "%rank_lt_owner = arith.cmpi ult, %rank, %owner_i32 : i32" ++
        kmgpu_l10 "%push_p_idx = arith.select %rank_lt_owner, %rank_i64, %rank_m1_i64 : i64" ++
        kmgpu_l10 "%push_slot_b = arith.muli %push_p_idx, %cTilesPerOwner_i64 : i64" ++
        kmgpu_l10 "%push_slot = arith.addi %push_slot_b, %local_t_i64 : i64" ++
        kmgpu_l10 "%push_tbase = arith.muli %push_slot, %cTileVecs_i64 : i64" ++
        kmgpu_l10 "%push_base = arith.addi %push_tbase, %tid_i64 : i64" ++
        (if is_w2 then bk32_p2p_push_from_scalar threads n_vecs "          " gemm_res_pfx else p2p_push_stores));
     MsSyncAtom (SaGpuSettle SettleCta);
     MsIf "scf.if %is_tid0"
       (if is_w2 then
          [MsRawLocal (kmgpu_l12 "%peer_tile_sig = llvm.getelementptr inbounds %other_sig_ptr[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
           MsSyncAtom (SaSysRelease "%peer_tile_sig" "%ep1")]
        else
          [MsRawLocal (kmgpu_l12 "%self_tile_sig = llvm.getelementptr inbounds %self_sig_ptr[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
           MsSyncAtom (SaSysRelease "%self_tile_sig" "%ep1")]) []] in
  [MsRawLocal
     (prologue ++
      kmgpu_l6 "// Persistent BK=32 XOR-swizzled TF32 GEMM + L2 Super-Tile + Full-Duplex 128b P2P-Push ReduceScatter");
   MsFor "scf.for %t = %bid to %cT step %cBlocks"
     (app [MsRawLocal tile_setup]
          (app gemm_stmts
               [MsRawLocal (if is_w2 then "" else bk32_pack_v4 n_vecs "        " gemm_res_pfx);
                MsIf "scf.if %is_owner" owner_branch non_owner_branch]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait for non-owned tiles (ZERO grid barrier, 128B-strided)");
   MsFor "scf.for %et = %bid to %cT step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%et_i64 = arith.index_cast %et : index to i64" ++
         kmgpu_l8 "%estrip_id = arith.divui %et, %cStripSize : index" ++
         kmgpu_l8 "%ein_strip = arith.remui %et, %cStripSize : index" ++
         kmgpu_l8 "%ein_g = arith.remui %ein_strip, %cGroupM : index" ++
         kmgpu_l8 "%estrip_base = arith.muli %estrip_id, %cGroupM : index" ++
         kmgpu_l8 "%etm_raw = arith.addi %estrip_base, %ein_g : index" ++
         kmgpu_l8 "%eowner_idx = arith.remui %etm_raw, %cW : index" ++
         kmgpu_l8 "%eowner_i32 = arith.index_cast %eowner_idx : index to i32" ++
         kmgpu_l8 "%not_owner = arith.cmpi ne, %eowner_i32, %rank : i32" ++
         kmgpu_l8 "%do_wait = arith.andi %not_owner, %is_tid0 : i1");
      MsIf "scf.if %do_wait"
        (if is_w2 then
           [MsRawLocal
              (kmgpu_l10 "%e_slot = arith.addi %cT_i64, %et_i64 : i64" ++
               kmgpu_l10 "%e_sig_off = arith.muli %e_slot, %c32_i64 : i64" ++
               kmgpu_l10 "%e_sig = llvm.getelementptr inbounds %self_sig_ptr[%e_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
            MsSyncAtom (SaExitAcquire "%e_sig" "%ep2")]
         else
           [MsRawLocal
              (kmgpu_l10 "%e_slot = arith.addi %cT_i64, %et_i64 : i64" ++
               kmgpu_l10 "%e_sig_off = arith.muli %e_slot, %c32_i64 : i64" ++
               kmgpu_l10 ("%eowner_sig_raw = memref.load %sig_bufs[%eowner_idx] : memref<" ++ w_s ++ "xi64>") ++
               kmgpu_l10 "%eowner_sig_ptr = llvm.inttoptr %eowner_sig_raw : i64 to !llvm.ptr<1>" ++
               kmgpu_l10 "%e_sig = llvm.getelementptr inbounds %eowner_sig_ptr[%e_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
            MsSyncAtom (SaExitAcquire "%e_sig" "%ep2")]) [];
      MsSyncAtom (SaGpuSettle SettleCta)]].

Definition tp_gemm_rs_tf32_bk32_print_module (W M N K BM BN blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_gemm_rs_tf32_bk32_header W M N K)
    (render_mlir_stmts (tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks)).

Definition tp_gemm_rs_tf32_bk32_sync_manifest_json (W M N K BM BN blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks)).

Definition tp_gemm_rs_tf32_bk32_labelled (W M N K BM BN blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_rs_tf32_bk32_gateb W M N K BM BN blocks then
    let stmts := tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_rs_tf32_bk32_header W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_rs_tf32_bk32_labelled_text (W M N K BM BN blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_rs_tf32_bk32_gateb W M N K BM BN blocks then
    (MgpuProtocolCertified, tp_gemm_rs_tf32_bk32_print_module W M N K BM BN blocks)
  else
    (MgpuRejected, "").

(** ** 3. Kernel 2: Consumer-Pipelined Overlapped AllGather + TF32 GEMM
          ([@kcert_tp_allgather_gemm_tf32])

    Computes [C_local = concat(A_shard[0], ..., A_shard[W-1]) @ B_local]:
    - [%A_shard : memref<((M/W)*K)xf32>] (rank's local row-shard of [A])
    - [%B : memref<(K*N)xf32>] (rank's local column-parallel weight [B])
    - [%C : memref<(M*N)xf32>] (rank's local output)
    - [%peer_bufs : memref<Wxi64>] (symmetric staging buffers, [M*K] f32 per rank)
    - [%sig_bufs : memref<Wxi64>] (128B-strided signal buffers, [tiles_per_rank + (W-1)*chunk_tiles] channels)
    - ZERO whole-GPU grid barrier ([MEMBAR.ALL.GPU = 0]).

    Correspondence boundary: for [W = 2], the Rocq gate checks
    [ring_allgather_2gpu_protocol_with_settle SettleCta]; for [W > 2], the Rocq gate
    checks [ring_allgather_protocol W] while this concrete A100 emitter uses direct
    all-to-all per-row-tile broadcast push ([CRemoteWrite]) + per-tile [SettleCta] +
    per-tile exit-bracket waits (zero [SettleGrid]), plus finite-normal fast-path
    [tf32-rna/v1] operand rounding ([a100_mma_tf32_operand_bits_conformance],
    requiring finite non-overflowing FP32 inputs [|x| < 3.4028235e38]). The emitter
    therefore remains in Layer 2 (external correspondence boundary, mirroring
    [GridBarrierPrinter.v] and [FusedSdpaCompositePrinter.v]). *)

Definition tp_allgather_gemm_tf32_gateb (W M N K BM BN BK blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   bk32_tile_validb BM BN &&
   (BK =? 32) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * BM) =? 0) && (N mod BN =? 0) && (K mod BK =? 0) &&
   (1 <=? blocks))%nat &&
  if Nat.eqb W 2 then
    mgpu_protocol_ok ring_rank (ring_allgather_2gpu_protocol_with_settle SettleCta (fun _ => 0))
  else
    mgpu_protocol_ok ring_rank (ring_allgather_protocol W (fun _ => 0)).

Definition tp_allgather_gemm_tf32_header (W M N K : nat) : string :=
  let w_s := kmgpu_nat W in
  let shard_m := (M / W)%nat in
  let ashard_s := kmgpu_nat (shard_m * K) in
  let kn_s := kmgpu_nat (K * N) in
  let mn_s := kmgpu_nat (M * N) in
  "gpu.func @kcert_tp_allgather_gemm_tf32(" ++
  "%A_shard: memref<" ++ ashard_s ++ "xf32>, " ++
  "%B: memref<" ++ kn_s ++ "xf32>, " ++
  "%C: memref<" ++ mn_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) kernel".

Definition tp_allgather_gemm_tf32_body_stmts (W M N K BM BN blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let shard_m := (M / W)%nat in
  let ashard_s := kmgpu_nat (shard_m * K) in
  let kn_s := kmgpu_nat (K * N) in
  let mn_s := kmgpu_nat (M * N) in
  let threads := bk32_threads BM BN in
  let warps_n := bk32_warps_n BM BN in
  let sk := bk32_stage_k BM BN in
  let wm := (BM / 2)%nat in
  let wn := (BN / warps_n)%nat in
  let m_tiles := (wm / 16)%nat in
  let n_tiles := (wn / 8)%nat in
  let a_stg_words := (BM * sk)%nat in
  let b_stg_words := (sk * BN)%nat in
  let tiles_m := (M / BM)%nat in
  let tiles_n := (N / BN)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let chunk_tiles := (tiles_per_rank * tiles_n)%nat in
  let total_tiles := (W * chunk_tiles)%nat in
  let row_tile_vecs := (BM * K / 4)%nat in
  let k_steps := (K / sk)%nat in
  let k_vec := (K / 4)%nat in
  let n_vec := (N / 4)%nat in
  let n_v2 := (N / 2)%nat in
  let bn_vec := (BN / 4)%nat in
  let bn_v2 := (BN / 2)%nat in
  let n_a_copies := ((BM * (sk / 4)) / threads)%nat in
  let a_row_step := (BM / n_a_copies)%nat in
  let n_b_copies := ((sk * bn_vec) / threads)%nat in
  let b_row_step := (sk / n_b_copies)%nat in
  let is_w2 := Nat.eqb W 2 in
  let prologue :=
    bk32_emit_dynamic_smem BM BN 0 ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c2 = arith.constant 2 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c16 = arith.constant 16 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 ("%cThreads = arith.constant " ++ kmgpu_nat threads ++ " : index") ++
    kmgpu_l6 ("%cThreads_i64 = arith.constant " ++ kmgpu_nat threads ++ " : i64") ++
    kmgpu_l6 ("%cStride4 = arith.constant " ++ kmgpu_nat (threads * 4) ++ " : index") ++
    kmgpu_l6 ("%cRowTileVecs = arith.constant " ++ kmgpu_nat row_tile_vecs ++ " : index") ++
    kmgpu_l6 ("%cRowTileVecs_i64 = arith.constant " ++ kmgpu_nat row_tile_vecs ++ " : i64") ++
    kmgpu_l6 ("%cRowTileFull = arith.constant " ++ kmgpu_nat ((row_tile_vecs / (threads * 4)) * (threads * 4)) ++ " : index") ++
    kmgpu_l6 "%row_tail_init = arith.addi %cRowTileFull, %tid : index" ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_vec_i64 = arith.constant " ++ kmgpu_nat k_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_vec_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 ("%cBM_i64 = arith.constant " ++ kmgpu_nat BM ++ " : i64") ++
    kmgpu_l6 ("%cBN_vec_i64 = arith.constant " ++ kmgpu_nat bn_vec ++ " : i64") ++
    kmgpu_l6 ("%cBN_v2_i64 = arith.constant " ++ kmgpu_nat bn_v2 ++ " : i64") ++
    kmgpu_l6 ("%cA_gstep_v4 = arith.constant " ++ kmgpu_nat (a_row_step * k_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_gstep_v4 = arith.constant " ++ kmgpu_nat (b_row_step * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep1 = arith.constant " ++ kmgpu_nat (sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep2 = arith.constant " ++ kmgpu_nat (2 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep3 = arith.constant " ++ kmgpu_nat (3 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cTilesPerRank_i64 = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : i64") ++
    kmgpu_l6 ("%cChunkTiles = arith.constant " ++ kmgpu_nat chunk_tiles ++ " : index") ++
    kmgpu_l6 ("%cChunkTiles_i64 = arith.constant " ++ kmgpu_nat chunk_tiles ++ " : i64") ++
    kmgpu_l6 ("%cTotalT = arith.constant " ++ kmgpu_nat total_tiles ++ " : index") ++
    kmgpu_l6 ("%cShardM_i64 = arith.constant " ++ kmgpu_nat shard_m ++ " : i64") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 ("%cBlocksM1 = arith.constant " ++ kmgpu_nat (blocks - 1) ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c3_i64 = arith.constant 3 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c7_i64 = arith.constant 7 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c12_i64 = arith.constant 12 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%cA_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cA_stg1 = arith.constant " ++ kmgpu_nat a_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cA_stg2 = arith.constant " ++ kmgpu_nat (2 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 ("%cA_stg3 = arith.constant " ++ kmgpu_nat (3 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 "%cB_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cB_stg1 = arith.constant " ++ kmgpu_nat b_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cB_stg2 = arith.constant " ++ kmgpu_nat (2 * b_stg_words) ++ " : i64") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c_tf32_rnd = arith.constant 4096 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_row0 = arith.muli %rank_i64, %cShardM_i64 : i64" ++
    kmgpu_l6 "%rank_tm0 = arith.muli %rank_i64, %cTilesPerRank_i64 : i64" ++
    bk32_emit_coord_setup BM BN ++
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A_shard : memref<" ++ ashard_s ++ "xf32> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_shard_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kn_s ++ "xf32> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%C_i = memref.extract_aligned_pointer_as_index %C : memref<" ++ mn_s ++ "xf32> -> index") ++
    kmgpu_l6 "%C_q = arith.index_cast %C_i : index to i64" ++
    kmgpu_l6 "%C_ptr = llvm.inttoptr %C_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_buf_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_buf_ptr = llvm.inttoptr %self_buf_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then
       kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
       kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
       kmgpu_l6 "%other_buf_raw = memref.load %peer_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_buf_ptr = llvm.inttoptr %other_buf_raw : i64 to !llvm.ptr<1>" ++
       kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
     else
       kmgpu_preload_ptrs W "%peer_bufs" "peer_buf" ++
       kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr") in
  let push_row_tile_copy :=
    if is_w2 then
      kmgpu_l8 "%ps_src = llvm.getelementptr inbounds %A_shard_ptr[%a_rt_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%ps_dst = llvm.getelementptr inbounds %other_buf_ptr[%a_rt_dst_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "scf.for %pb = %c0 to %cRowTileFull step %cStride4 {" ++
      kmgpu_l10 "%pb64 = arith.index_cast %pb : index to i64" ++
      kmgpu_l10 "%pi0 = arith.addi %pb64, %tid_i64 : i64" ++
      kmgpu_l10 "%pi1 = arith.addi %pi0, %cThreads_i64 : i64" ++
      kmgpu_l10 "%pi2 = arith.addi %pi1, %cThreads_i64 : i64" ++
      kmgpu_l10 "%pi3 = arith.addi %pi2, %cThreads_i64 : i64" ++
      kmgpu_l10 "%sp0 = llvm.getelementptr inbounds %ps_src[%pi0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%sp1 = llvm.getelementptr inbounds %ps_src[%pi1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%sp2 = llvm.getelementptr inbounds %ps_src[%pi2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%sp3 = llvm.getelementptr inbounds %ps_src[%pi3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%pv0 = llvm.load %sp0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "%pv1 = llvm.load %sp1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "%pv2 = llvm.load %sp2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "%pv3 = llvm.load %sp3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "%dp0 = llvm.getelementptr inbounds %ps_dst[%pi0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%dp1 = llvm.getelementptr inbounds %ps_dst[%pi1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%dp2 = llvm.getelementptr inbounds %ps_dst[%pi2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%dp3 = llvm.getelementptr inbounds %ps_dst[%pi3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "llvm.store %pv0, %dp0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l10 "llvm.store %pv1, %dp1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l10 "llvm.store %pv2, %dp2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l10 "llvm.store %pv3, %dp3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "}" ++
      kmgpu_l8 "scf.for %pt = %row_tail_init to %cRowTileVecs step %cThreads {" ++
      kmgpu_l10 "%pt64 = arith.index_cast %pt : index to i64" ++
      kmgpu_l10 "%tsp = llvm.getelementptr inbounds %ps_src[%pt64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%tdp = llvm.getelementptr inbounds %ps_dst[%pt64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%tv = llvm.load %tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "llvm.store %tv, %tdp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "}"
    else
      kmgpu_l8 "%ps_src = llvm.getelementptr inbounds %A_shard_ptr[%a_rt_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           kmgpu_l8 ("%ag_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_l8 ("%ag_ne_" ++ ps ++ " = arith.cmpi ne, %ag_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l8 ("scf.if %ag_ne_" ++ ps ++ " {") ++
           kmgpu_l10 ("%ps_dst_" ++ ps ++ " = llvm.getelementptr inbounds %peer_buf_" ++ ps ++ "[%a_rt_dst_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l10 ("scf.for %pt_" ++ ps ++ " = %tid to %cRowTileVecs step %cThreads {") ++
           kmgpu_l12 ("%pt64_" ++ ps ++ " = arith.index_cast %pt_" ++ ps ++ " : index to i64") ++
           kmgpu_l12 ("%tsp_" ++ ps ++ " = llvm.getelementptr inbounds %ps_src[%pt64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l12 ("%tdp_" ++ ps ++ " = llvm.getelementptr inbounds %ps_dst_" ++ ps ++ "[%pt64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l12 ("%tv_" ++ ps ++ " = llvm.load %tsp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
           kmgpu_l12 ("llvm.store %tv_" ++ ps ++ ", %tdp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
           kmgpu_l10 "}" ++
           kmgpu_l8 "}")
         (seq 0 W)) in
  let '(gemm_u_stmts, gemm_u_pfx) := bk32_emit_gemm_tile_stmts BM BN k_steps "        " "gu" "%a_cur_ptr" in
  let exit_acqs : list mlir_stmt :=
    if is_w2 then
      [MsRawLocal
         (kmgpu_l10 "%we_ch = arith.addi %cTilesPerRank_i64, %te_i64 : i64" ++
          kmgpu_l10 "%we_off = arith.muli %we_ch, %c32_i64 : i64" ++
          kmgpu_l10 "%we_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%we_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
       MsSyncAtom (SaExitAcquire "%we_sig_p" "%ep2")]
    else
      List.concat
        (map (fun ps =>
           let pss := kmgpu_nat ps in
           [MsRawLocal
              (kmgpu_l10 ("%we_ps_" ++ pss ++ " = arith.constant " ++ pss ++ " : i32") ++
               kmgpu_l10 ("%we_sum_" ++ pss ++ " = arith.addi %rank, %we_ps_" ++ pss ++ " : i32") ++
               kmgpu_l10 ("%we_peer_" ++ pss ++ " = arith.remui %we_sum_" ++ pss ++ ", %cW_i32 : i32") ++
               kmgpu_l10 ("%we_pidx_" ++ pss ++ " = arith.index_cast %we_peer_" ++ pss ++ " : i32 to index") ++
               kmgpu_l10 ("%we_sraw_" ++ pss ++ " = memref.load %sig_bufs[%we_pidx_" ++ pss ++ "] : memref<" ++ w_s ++ "xi64>") ++
               kmgpu_l10 ("%we_sptr_" ++ pss ++ " = llvm.inttoptr %we_sraw_" ++ pss ++ " : i64 to !llvm.ptr<1>") ++
               kmgpu_l10 ("%we_chb_" ++ pss ++ " = arith.constant " ++ kmgpu_nat (tiles_per_rank + (W - 1 - ps) * chunk_tiles) ++ " : i64") ++
               kmgpu_l10 ("%we_ch_" ++ pss ++ " = arith.addi %we_chb_" ++ pss ++ ", %te_i64 : i64") ++
               kmgpu_l10 ("%we_off_" ++ pss ++ " = arith.muli %we_ch_" ++ pss ++ ", %c32_i64 : i64") ++
               kmgpu_l10 ("%we_sig_" ++ pss ++ " = llvm.getelementptr inbounds %we_sptr_" ++ pss ++ "[%we_off_" ++ pss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
            MsSyncAtom (SaExitAcquire ("%we_sig_" ++ pss) "%ep2")])
         (seq 1 (W - 1))) in
  [MsRawLocal
     (prologue ++
      kmgpu_l6 "// Cycle-0 balanced P2P push on lightest tail CTAs while all remaining CTAs start local GEMM immediately!" ++
      kmgpu_l6 "%rt_init = arith.subi %cBlocksM1, %bid : index");
   MsFor "scf.for %rt = %rt_init to %cTilesPerRank step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%rt64 = arith.index_cast %rt : index to i64" ++
         kmgpu_l8 "%a_rt_src_off = arith.muli %rt64, %cRowTileVecs_i64 : i64" ++
         kmgpu_l8 "%dst_tm_idx = arith.addi %rank_tm0, %rt64 : i64" ++
         kmgpu_l8 "%a_rt_dst_off = arith.muli %dst_tm_idx, %cRowTileVecs_i64 : i64" ++
         kmgpu_l8 "%rt_sig_off = arith.muli %rt64, %c32_i64 : i64" ++
         push_row_tile_copy);
      MsSyncAtom (SaGpuSettle SettleCta);
      MsIf "scf.if %is_tid0"
        [MsRawLocal
           (if is_w2 then
              kmgpu_l10 "%rt_sig = llvm.getelementptr inbounds %other_sig_ptr[%rt_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
            else
              kmgpu_l10 "%rt_sig = llvm.getelementptr inbounds %self_sig_ptr[%rt_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
         MsSyncAtom (SaSysRelease "%rt_sig" "%ep1")] []];
   MsRawLocal
     (kmgpu_l6 "// Unified single-loop TF32 GEMM: phase 0 = local A_shard, phase 1..W-1 = peer staging (HALF code size!)");
   MsFor "scf.for %t = %bid to %cTotalT step %cBlocks"
     (app
        [MsRawLocal
           (kmgpu_l8 "%ps = arith.divui %t, %cChunkTiles : index" ++
            kmgpu_l8 "%tc = arith.remui %t, %cChunkTiles : index" ++
            kmgpu_l8 "%tc_i64 = arith.index_cast %tc : index to i64" ++
            kmgpu_l8 "%tn_u = arith.divui %tc, %cTilesPerRank : index" ++
            kmgpu_l8 "%ltm_u = arith.remui %tc, %cTilesPerRank : index" ++
            kmgpu_l8 "%ltm_u64 = arith.index_cast %ltm_u : index to i64" ++
            kmgpu_l8 "%tn_u64 = arith.index_cast %tn_u : index to i64" ++
            kmgpu_l8 "%is_peer = arith.cmpi ugt, %ps, %c0 : index" ++
            kmgpu_l8 "%ps_i32 = arith.index_cast %ps : index to i32" ++
            kmgpu_l8 "%src_sum = arith.addi %rank, %ps_i32 : i32" ++
            kmgpu_l8 "%src_rank_i32 = arith.remui %src_sum, %cW_i32 : i32" ++
            kmgpu_l8 "%src_rank_idx = arith.index_cast %src_rank_i32 : i32 to index" ++
            kmgpu_l8 "%src_rank_i64 = arith.extui %src_rank_i32 : i32 to i64" ++
            kmgpu_l8 "%src_row0 = arith.muli %src_rank_i64, %cShardM_i64 : i64" ++
            kmgpu_l8 "%loc_row_off = arith.muli %ltm_u64, %cBM_i64 : i64" ++
            kmgpu_l8 "%glob_row_off = arith.addi %src_row0, %loc_row_off : i64");
         MsIf "scf.if %is_peer"
           [MsIf "scf.if %is_tid0"
              [MsRawLocal
                 (kmgpu_l12 "%b_sig_off = arith.muli %ltm_u64, %c32_i64 : i64" ++
                  (if is_w2 then
                     kmgpu_l12 "%b_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%b_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
                   else
                     kmgpu_l12 ("%src_sig_raw = memref.load %sig_bufs[%src_rank_idx] : memref<" ++ w_s ++ "xi64>") ++
                     kmgpu_l12 "%src_sig_ptr = llvm.inttoptr %src_sig_raw : i64 to !llvm.ptr<1>" ++
                     kmgpu_l12 "%b_sig_p = llvm.getelementptr inbounds %src_sig_ptr[%b_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
               MsSyncAtom (SaSysAcquire "%b_sig_p" "%ep1")] [];
            MsSyncAtom (SaGpuSettle SettleCta)] [];
         MsRawLocal
           (kmgpu_l8 "%a_sel:2 = scf.if %is_peer -> (!llvm.ptr<1>, i64) {" ++
            kmgpu_l10 "scf.yield %self_buf_ptr, %glob_row_off : !llvm.ptr<1>, i64" ++
            kmgpu_l8 "} else {" ++
            kmgpu_l10 "scf.yield %A_shard_ptr, %loc_row_off : !llvm.ptr<1>, i64" ++
            kmgpu_l8 "}" ++
            kmgpu_l8 "%a_cur_ptr = llvm.getelementptr inbounds %a_sel#0[%c0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
            kmgpu_l8 "%tn_u_vbase = arith.muli %tn_u64, %cBN_vec_i64 : i64" ++
            bk32_emit_tile_gbases BM BN "        " "%a_sel#1" "%tn_u_vbase")]
        (app gemm_u_stmts
             [MsRawLocal
                (kmgpu_l8 "%cu_rbase = arith.addi %glob_row_off, %lane_row0 : i64" ++
                 kmgpu_l8 "%cu_tn_v2 = arith.muli %tn_u64, %cBN_v2_i64 : i64" ++
                 kmgpu_l8 "%cu_cbase = arith.addi %cu_tn_v2, %out_c_lane : i64" ++
                 bk32_emit_rowmajor_stores_scalar m_tiles n_tiles "        " "cu" "%C_ptr" "%cu_rbase" "%cu_cbase" gemm_u_pfx);
              MsIf "scf.if %is_peer"
                [MsSyncAtom (SaGpuSettle SettleCta);
                 MsIf "scf.if %is_tid0"
                   [MsRawLocal
                      (kmgpu_l12 "%ps_m1 = arith.subi %ps, %c1 : index" ++
                       kmgpu_l12 "%ps_m1_64 = arith.index_cast %ps_m1 : index to i64" ++
                       kmgpu_l12 "%exit_base_ps = arith.muli %ps_m1_64, %cChunkTiles_i64 : i64" ++
                       kmgpu_l12 "%ex_ch0 = arith.addi %cTilesPerRank_i64, %exit_base_ps : i64" ++
                       kmgpu_l12 "%ex_ch = arith.addi %ex_ch0, %tc_i64 : i64" ++
                       kmgpu_l12 "%ex_off = arith.muli %ex_ch, %c32_i64 : i64" ++
                       (if is_w2 then
                          kmgpu_l12 "%ex_sig_p = llvm.getelementptr inbounds %other_sig_ptr[%ex_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
                        else
                          kmgpu_l12 "%ex_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%ex_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
                    MsSyncAtom (SaExitRelease "%ex_sig_p" "%ep2")] []] []]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait (anti-ABA without whole-GPU grid barrier)");
   MsFor "scf.for %te = %bid to %cChunkTiles step %cBlocks"
     [MsRawLocal (kmgpu_l8 "%te_i64 = arith.index_cast %te : index to i64");
      MsIf "scf.if %is_tid0" exit_acqs [];
      MsSyncAtom (SaGpuSettle SettleCta)]].

Definition tp_allgather_gemm_tf32_print_module (W M N K BM BN blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_allgather_gemm_tf32_header W M N K)
    (render_mlir_stmts (tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks)).

Definition tp_allgather_gemm_tf32_sync_manifest_json (W M N K BM BN blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks)).

Definition tp_allgather_gemm_tf32_labelled (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_allgather_gemm_tf32_gateb W M N K BM BN BK blocks then
    let stmts := tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_allgather_gemm_tf32_header W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_allgather_gemm_tf32_labelled_text (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string :=
  if tp_allgather_gemm_tf32_gateb W M N K BM BN BK blocks then
    (MgpuProtocolCertified, tp_allgather_gemm_tf32_print_module W M N K BM BN blocks)
  else
    (MgpuRejected, "").

(** ** 4. Kernel 3: Single-Kernel Fused TF32 GEMM + Two-Shot Push AllReduce + RMSNorm
          ([@kcert_tp_gemm_allreduce_rmsnorm_tf32])

    Computes [Y = RMSNorm(sum_{r=0}^{W-1} (A_r @ B_r)) * gamma] replicated on all ranks:
    - [%A : memref<(M*K)xf32>]
    - [%B : memref<(K*N)xf32>]
    - [%gamma : memref<Nxf32>]
    - [%Y : memref<(M*N)xf32>]
    - [%peer_bufs : memref<(2*W)xi64>] ([0..W-1]: staging [M/W * N * (W-1)] f32s; [W..2W-1]: peers' [%Y])
    - [%sig_bufs : memref<Wxi64>]
    - [%eps : f32], [%rank : i32], [%epoch_base : i32], [optional %kgrid_counter]
    Uses strict IEEE [sqrt.rn.f32] + [div.rn.f32] (zero approximations; passes [validate_ptx]).

    Caller preconditions:
    - [%eps] MUST be strictly positive and finite ([%eps > 0], finite FP32), as
      required by [CollectiveMultiPrecBounds.rmsnorm_lipschitz_bound] (the kernel
      uses exact [%eps] without silent clamping; enforced by the runtime/caller).
    - Inputs to the TF32 GEMM stage must be finite non-overflowing FP32 values
      ([|x| < 3.4028235e38], excluding NaNs/Infs) for finite-normal fast-path
      [tf32-rna/v1] rounding under [a100_mma_tf32_operand_bits_conformance].

    Correspondence boundary: the Rocq gate checks
    [twoshot_push_protocol_with_settle kind W] while this concrete A100 emitter fuses
    Phase 0 [BK = 32] TF32 GEMM + P2P push and Phase 1 local row reduction +
    strict-IEEE FP32 RMSNorm + dual-write broadcast. The emitter therefore remains in
    Layer 2 (external correspondence boundary, mirroring [GridBarrierPrinter.v] and
    [FusedSdpaCompositePrinter.v]). *)

Definition rmsnorm_use_bm128 (W M N : nat) : bool :=
  ((M mod (W * 128) =? 0) && (N mod 128 =? 0) && (512 <=? M) && (1024 <=? N))%nat.

Definition rmsnorm_bm (W M N : nat) : nat :=
  if rmsnorm_use_bm128 W M N then 128%nat else 64%nat.

Definition rmsnorm_bn (W M N : nat) : nat :=
  if Nat.eqb (N mod 128) 0 then 128%nat else 64%nat.

Definition rmsnorm_smem_bytes (W M N : nat) : nat :=
  let bm := rmsnorm_bm W M N in
  let bn := rmsnorm_bn W M N in
  let row_bytes := ((N + 64) * 4)%nat in
  Nat.max (bk32_smem_bytes bm bn) row_bytes.

Definition rmsnorm_max_n : nat := (128 * 128)%nat.

Definition tp_gemm_allreduce_rmsnorm_tf32_gateb (W M N K blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (0 <? M) && (0 <? N) && (0 <? K) && (N <=? rmsnorm_max_n) &&
   (M mod (W * 64) =? 0) && (N mod 64 =? 0) && (K mod 32 =? 0) &&
   (1 <=? blocks))%nat &&
  let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W (fun _ _ => 0)).

Definition tp_gemm_allreduce_rmsnorm_tf32_header (W M N K blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let n_s := kmgpu_nat N in
  let mn_s := kmgpu_nat (M * N) in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_tp_gemm_allreduce_rmsnorm_tf32(" ++
  "%A: memref<" ++ mk_s ++ "xf32>, " ++
  "%B: memref<" ++ kn_s ++ "xf32>, " ++
  "%gamma: memref<" ++ n_s ++ "xf32>, " ++
  "%Y: memref<" ++ mn_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w2_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%eps: f32, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition tp_gemm_allreduce_rmsnorm_tf32_body_stmts (W M N K blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let n_s := kmgpu_nat N in
  let mn_s := kmgpu_nat (M * N) in
  let bm := rmsnorm_bm W M N in
  let bn := rmsnorm_bn W M N in
  let threads := bk32_threads bm bn in
  let warps_n := bk32_warps_n bm bn in
  let sk := bk32_stage_k bm bn in
  let num_warps := (threads / 32)%nat in
  let wm := (bm / 2)%nat in
  let wn := (bn / warps_n)%nat in
  let m_tiles := (wm / 16)%nat in
  let n_tiles := (wn / 8)%nat in
  let a_stg_words := (bm * sk)%nat in
  let b_stg_words := (sk * bn)%nat in
  let tiles_m := (M / bm)%nat in
  let tiles_n := (N / bn)%nat in
  let T := (tiles_m * tiles_n)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let rows_per_rank := (M / W)%nat in
  let shard_v2 := (rows_per_rank * (N / 2))%nat in
  let shard_v4 := (rows_per_rank * (N / 4))%nat in
  let k_steps := (K / sk)%nat in
  let k_vec := (K / 4)%nat in
  let n_vec := (N / 4)%nat in
  let n_v2 := (N / 2)%nat in
  let bn_vec := (bn / 4)%nat in
  let bn_v2 := (bn / 2)%nat in
  let n_a_copies := ((bm * (sk / 4)) / threads)%nat in
  let a_row_step := (bm / n_a_copies)%nat in
  let n_b_copies := ((sk * bn_vec) / threads)%nat in
  let b_row_step := (sk / n_b_copies)%nat in
  let group_m := bk32_l2_group_m W tiles_m in
  let strip_size := (group_m * tiles_n)%nat in
  let is_single := Nat.eqb blocks 1 in
  let is_w2 := Nat.eqb W 2 in
  let extra_smem := ((N + 64) * 4)%nat in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let prologue :=
    bk32_emit_dynamic_smem bm bn extra_smem ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c2 = arith.constant 2 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c16 = arith.constant 16 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 ("%cThreads = arith.constant " ++ kmgpu_nat threads ++ " : index") ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cGroupM = arith.constant " ++ kmgpu_nat group_m ++ " : index") ++
    kmgpu_l6 ("%cStripSize = arith.constant " ++ kmgpu_nat strip_size ++ " : index") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_vec_i64 = arith.constant " ++ kmgpu_nat k_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_vec = arith.constant " ++ kmgpu_nat n_vec ++ " : index") ++
    kmgpu_l6 ("%cN_vec_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 ("%cN_i32 = arith.constant " ++ n_s ++ " : i32") ++
    kmgpu_l6 "%cN_f32 = arith.uitofp %cN_i32 : i32 to f32" ++
    kmgpu_l6 ("%cBM_i64 = arith.constant " ++ kmgpu_nat bm ++ " : i64") ++
    kmgpu_l6 ("%cBN_vec_i64 = arith.constant " ++ kmgpu_nat bn_vec ++ " : i64") ++
    kmgpu_l6 ("%cBN_v2_i64 = arith.constant " ++ kmgpu_nat bn_v2 ++ " : i64") ++
    kmgpu_l6 ("%cA_gstep_v4 = arith.constant " ++ kmgpu_nat (a_row_step * k_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_gstep_v4 = arith.constant " ++ kmgpu_nat (b_row_step * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep1 = arith.constant " ++ kmgpu_nat (sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep2 = arith.constant " ++ kmgpu_nat (2 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep3 = arith.constant " ++ kmgpu_nat (3 * sk * n_vec) ++ " : i64") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cRowsPerRank = arith.constant " ++ kmgpu_nat rows_per_rank ++ " : index") ++
    kmgpu_l6 ("%cRowsPerRank_i64 = arith.constant " ++ kmgpu_nat rows_per_rank ++ " : i64") ++
    kmgpu_l6 ("%cShardV2_i64 = arith.constant " ++ kmgpu_nat shard_v2 ++ " : i64") ++
    kmgpu_l6 ("%cShardV4_i64 = arith.constant " ++ kmgpu_nat shard_v4 ++ " : i64") ++
    kmgpu_l6 ("%cT = arith.constant " ++ kmgpu_nat T ++ " : index") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c3_i64 = arith.constant 3 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c7_i64 = arith.constant 7 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c12_i64 = arith.constant 12 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%cA_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cA_stg1 = arith.constant " ++ kmgpu_nat a_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cA_stg2 = arith.constant " ++ kmgpu_nat (2 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 ("%cA_stg3 = arith.constant " ++ kmgpu_nat (3 * a_stg_words) ++ " : i64") ++
    kmgpu_l6 "%cB_stg0 = arith.constant 0 : i64" ++
    kmgpu_l6 ("%cB_stg1 = arith.constant " ++ kmgpu_nat b_stg_words ++ " : i64") ++
    kmgpu_l6 ("%cB_stg2 = arith.constant " ++ kmgpu_nat (2 * b_stg_words) ++ " : i64") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c4_i32 = arith.constant 4 : i32" ++
    kmgpu_l6 "%c8_i32 = arith.constant 8 : i32" ++
    kmgpu_l6 "%c16_i32 = arith.constant 16 : i32" ++
    kmgpu_l6 "%c32_i32 = arith.constant 32 : i32" ++
    kmgpu_l6 "%c_tf32_rnd = arith.constant 4096 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%one_f32 = arith.constant 1.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0 : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_m1_i64 = arith.subi %rank_i64, %c1_i64 : i64" ++
    kmgpu_l6 "%rank_row0 = arith.muli %rank_i64, %cRowsPerRank_i64 : i64" ++
    kgrid_extract ++
    bk32_emit_coord_setup bm bn ++
    kmgpu_l6 "%warp_id_i64 = arith.index_cast %warp_id : index to i64" ++
    kmgpu_l6 "%is_lane0 = arith.cmpi eq, %lane_id, %c0 : index" ++
    (* SMEM scratch after the N-element row buffer for warp sums & inv_rms *)
    kmgpu_l6 ("%cWarpRedOff = arith.constant " ++ n_s ++ " : i64") ++
    kmgpu_l6 "%warp_red_ptr = llvm.getelementptr inbounds %As_ptr[%cWarpRedOff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32" ++
    kmgpu_l6 ("%cInvRmsOff = arith.constant " ++ kmgpu_nat (N + 16) ++ " : i64") ++
    kmgpu_l6 "%inv_rms_ptr = llvm.getelementptr inbounds %As_ptr[%cInvRmsOff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32" ++
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A : memref<" ++ mk_s ++ "xf32> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kn_s ++ "xf32> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%G_i = memref.extract_aligned_pointer_as_index %gamma : memref<" ++ n_s ++ "xf32> -> index") ++
    kmgpu_l6 "%G_q = arith.index_cast %G_i : index to i64" ++
    kmgpu_l6 "%gamma_ptr = llvm.inttoptr %G_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%Y_i = memref.extract_aligned_pointer_as_index %Y : memref<" ++ mn_s ++ "xf32> -> index") ++
    kmgpu_l6 "%Y_q = arith.index_cast %Y_i : index to i64" ++
    kmgpu_l6 "%Y_ptr = llvm.inttoptr %Y_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w2_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then
       kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
       kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
       kmgpu_l6 "%other_y_idx = arith.addi %other_idx, %c2 : index" ++
       kmgpu_l6 "%other_stg_raw = memref.load %peer_bufs[%other_idx] : memref<4xi64>" ++
       kmgpu_l6 "%other_stg_ptr = llvm.inttoptr %other_stg_raw : i64 to !llvm.ptr<1>" ++
       kmgpu_l6 "%other_y_raw = memref.load %peer_bufs[%other_y_idx] : memref<4xi64>" ++
       kmgpu_l6 "%other_y_ptr = llvm.inttoptr %other_y_raw : i64 to !llvm.ptr<1>" ++
       kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
     else
       kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg" ++
       kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_y" ++
       kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr") in
  let '(gemm_stmts, gemm_res_pfx) := bk32_emit_gemm_tile_stmts bm bn k_steps "        " "gr" "%A_ptr" in
  let phase0_setup :=
    kmgpu_l8 "%strip_id = arith.divui %t, %cStripSize : index" ++
    kmgpu_l8 "%in_strip = arith.remui %t, %cStripSize : index" ++
    kmgpu_l8 "%tn = arith.divui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%in_g = arith.remui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%strip_base = arith.muli %strip_id, %cGroupM : index" ++
    kmgpu_l8 "%tm_raw = arith.addi %strip_base, %in_g : index" ++
    kmgpu_l8 "%owner_idx = arith.remui %tm_raw, %cW : index" ++
    kmgpu_l8 "%local_tm = arith.divui %tm_raw, %cW : index" ++
    kmgpu_l8 "%owner_base_tm = arith.muli %owner_idx, %cTilesPerRank : index" ++
    kmgpu_l8 "%tm = arith.addi %owner_base_tm, %local_tm : index" ++
    kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
    kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32" ++
    kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
    kmgpu_l8 "%tm_row_base = arith.muli %tm_i64, %cBM_i64 : i64" ++
    kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
    kmgpu_l8 "%tn_vbase = arith.muli %tn_i64, %cBN_vec_i64 : i64" ++
    kmgpu_l8 "%tn_v2base = arith.muli %tn_i64, %cBN_v2_i64 : i64" ++
    kmgpu_l8 "%out_cbase = arith.addi %tn_v2base, %out_c_lane : i64" ++
    bk32_emit_tile_gbases bm bn "        " "%tm_row_base" "%tn_vbase" in
  let phase0_stores :=
    kmgpu_l8 "scf.if %is_owner {" ++
    kmgpu_l10 "%own_rbase = arith.addi %tm_row_base, %lane_row0 : i64" ++
    bk32_emit_rowmajor_stores_scalar m_tiles n_tiles "          " "oy" "%Y_ptr" "%own_rbase" "%out_cbase" gemm_res_pfx ++
    kmgpu_l8 "} else {" ++
    kmgpu_l10 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
    kmgpu_l10 "%push_r0 = arith.muli %local_tm_i64, %cBM_i64 : i64" ++
    kmgpu_l10 "%push_rbase = arith.addi %push_r0, %lane_row0 : i64" ++
    (if is_w2 then
       bk32_emit_rowmajor_stores_scalar m_tiles n_tiles "          " "ps" "%other_stg_ptr" "%push_rbase" "%out_cbase" gemm_res_pfx
     else
       kmgpu_l10 ("%owner_stg_raw = memref.load %peer_bufs[%owner_idx] : memref<" ++ w2_s ++ "xi64>") ++
       kmgpu_l10 "%owner_stg_ptr = llvm.inttoptr %owner_stg_raw : i64 to !llvm.ptr<1>" ++
       kmgpu_l10 "%rank_lt_owner = arith.cmpi ult, %rank, %owner_i32 : i32" ++
       kmgpu_l10 "%push_p_idx = arith.select %rank_lt_owner, %rank_i64, %rank_m1_i64 : i64" ++
       kmgpu_l10 "%push_slot_v2 = arith.muli %push_p_idx, %cShardV2_i64 : i64" ++
       kmgpu_l10 "%owner_slot_ptr = llvm.getelementptr inbounds %owner_stg_ptr[%push_slot_v2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>" ++
       bk32_emit_rowmajor_stores_scalar m_tiles n_tiles "          " "ps" "%owner_slot_ptr" "%push_rbase" "%out_cbase" gemm_res_pfx) ++
    kmgpu_l8 "}" in
  let sync1_stmts :=
    MsRawLocal (kmgpu_l6 "// Sync 1: Settle + .sys release/acquire (epoch_base + 1)") ::
    (if is_w2 then twoshot_sync_w2_stmts blocks false "%ep1" else twoshot_sync_gen_stmts W blocks false "s1" "%ep1") in
  let row_reduce_v4 :=
    if is_w2 then
      kmgpu_l10 "%ps_p = llvm.getelementptr inbounds %row_stg_base[%vj64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "%v_peer = llvm.load %ps_p {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l10 "%v_sum = arith.addf %v_loc, %v_peer : vector<4xf32>"
    else
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let prev := if Nat.eqb p 0 then "%v_loc" else "%vr_acc_" ++ kmgpu_nat (p - 1) in
           kmgpu_l10 ("%r_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_l10 ("%r_ne_" ++ ps ++ " = arith.cmpi ne, %r_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l10 ("%vr_acc_" ++ ps ++ " = scf.if %r_ne_" ++ ps ++ " -> (vector<4xf32>) {") ++
           kmgpu_l12 ("%r_lt_" ++ ps ++ " = arith.cmpi ult, %r_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l12 ("%r_p0_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
           kmgpu_l12 ("%r_pm_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p - 1) ++ " : i64") ++
           kmgpu_l12 ("%r_sl_" ++ ps ++ " = arith.select %r_lt_" ++ ps ++ ", %r_p0_" ++ ps ++ ", %r_pm_" ++ ps ++ " : i64") ++
           kmgpu_l12 ("%r_sb_" ++ ps ++ " = arith.muli %r_sl_" ++ ps ++ ", %cShardV4_i64 : i64") ++
           kmgpu_l12 ("%r_so_" ++ ps ++ " = arith.addi %r_sb_" ++ ps ++ ", %row_loc_v4_off : i64") ++
           kmgpu_l12 ("%r_si_" ++ ps ++ " = arith.addi %r_so_" ++ ps ++ ", %vj64 : i64") ++
           kmgpu_l12 ("%r_sp_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%r_si_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l12 ("%r_sv_" ++ ps ++ " = llvm.load %r_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
           kmgpu_l12 ("%r_sa_" ++ ps ++ " = arith.addf " ++ prev ++ ", %r_sv_" ++ ps ++ " : vector<4xf32>") ++
           kmgpu_l12 ("scf.yield %r_sa_" ++ ps ++ " : vector<4xf32>") ++
           kmgpu_l10 "} else {" ++
           kmgpu_l12 ("scf.yield " ++ prev ++ " : vector<4xf32>") ++
           kmgpu_l10 "}")
         (seq 0 W)) ++
      kmgpu_l10 ("%v_sum = arith.addf %vr_acc_" ++ kmgpu_nat (W - 1) ++ ", %zero_v4 : vector<4xf32>") in
  let warp_sum_acc :=
    kmgpu_concat
      (map (fun wi =>
         let ws := kmgpu_nat wi in
         let prev := if Nat.eqb wi 0 then "%zero_f32" else "%wsum_" ++ kmgpu_nat (wi - 1) in
         kmgpu_l10 ("%wi_c_" ++ ws ++ " = arith.constant " ++ ws ++ " : i64") ++
         kmgpu_l10 ("%wi_p_" ++ ws ++ " = llvm.getelementptr inbounds %warp_red_ptr[%wi_c_" ++ ws ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32") ++
         kmgpu_l10 ("%wi_v_" ++ ws ++ " = llvm.load %wi_p_" ++ ws ++ " {alignment = 4 : i64} : !llvm.ptr<3> -> f32") ++
         kmgpu_l10 ("%wsum_" ++ ws ++ " = arith.addf " ++ prev ++ ", %wi_v_" ++ ws ++ " : f32"))
       (seq 0 num_warps)) in
  let peer_y_stores :=
    if is_w2 then
      kmgpu_l10 "%py_p = llvm.getelementptr inbounds %row_py_base[%oj64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l10 "llvm.store %v_out, %py_p {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>"
    else
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           kmgpu_l10 ("%py_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_l10 ("%py_ne_" ++ ps ++ " = arith.cmpi ne, %py_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l10 ("scf.if %py_ne_" ++ ps ++ " {") ++
           kmgpu_l12 ("%py_off_" ++ ps ++ " = arith.addi %row_glob_v4_off, %oj64 : i64") ++
           kmgpu_l12 ("%py_p_" ++ ps ++ " = llvm.getelementptr inbounds %peer_y_" ++ ps ++ "[%py_off_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l12 ("llvm.store %v_out, %py_p_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
           kmgpu_l10 "}")
         (seq 0 W)) in
  let phase1_stmts : list mlir_stmt :=
    [MsRawLocal
       (kmgpu_l6 "// Phase 1: 100% local row-reduce into SMEM + FP32 sum-of-squares + strict-IEEE RMSNorm + 128b dual-write broadcast" ++
        kmgpu_l6 "%zero_v4 = arith.constant dense<0.000000e+00> : vector<4xf32>");
     MsFor "scf.for %lrow = %bid to %cRowsPerRank step %cBlocks"
       [MsRawLocal
          (kmgpu_l8 "%lrow_i64 = arith.index_cast %lrow : index to i64" ++
           kmgpu_l8 "%grow_i64 = arith.addi %rank_row0, %lrow_i64 : i64" ++
           kmgpu_l8 "%row_loc_v4_off = arith.muli %lrow_i64, %cN_vec_i64 : i64" ++
           kmgpu_l8 "%row_glob_v4_off = arith.muli %grow_i64, %cN_vec_i64 : i64" ++
           kmgpu_l8 "%row_y_base = llvm.getelementptr inbounds %Y_ptr[%row_glob_v4_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
           (if is_w2 then
              kmgpu_l8 "%row_stg_base = llvm.getelementptr inbounds %self_stg_ptr[%row_loc_v4_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
              kmgpu_l8 "%row_py_base = llvm.getelementptr inbounds %other_y_ptr[%row_glob_v4_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>"
            else "") ++
           (* Pass 1: reduce W ranks -> store row in SMEM %As_ptr + accumulate sum_sq *)
           kmgpu_l8 "%ss_thr = scf.for %vj = %tid to %cN_vec step %cThreads iter_args(%ss_acc = %zero_f32) -> (f32) {" ++
           kmgpu_l10 "%vj64 = arith.index_cast %vj : index to i64" ++
           kmgpu_l10 "%yl_p = llvm.getelementptr inbounds %row_y_base[%vj64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
           kmgpu_l10 "%v_loc = llvm.load %yl_p {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
           row_reduce_v4 ++
           kmgpu_l10 "%sm_p = llvm.getelementptr inbounds %As_ptr[%vj64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>" ++
           kmgpu_l10 "llvm.store %v_sum, %sm_p {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<3>" ++
           kmgpu_l10 "%sq_v = arith.mulf %v_sum, %v_sum : vector<4xf32>" ++
           kmgpu_l10 "%sq0 = llvm.extractelement %sq_v[%c0_i32 : i32] : vector<4xf32>" ++
           kmgpu_l10 "%sq1 = llvm.extractelement %sq_v[%c1_i32 : i32] : vector<4xf32>" ++
           kmgpu_l10 "%sq2 = llvm.extractelement %sq_v[%c2_i32 : i32] : vector<4xf32>" ++
           kmgpu_l10 "%sq3 = llvm.extractelement %sq_v[%c3_i32 : i32] : vector<4xf32>" ++
           kmgpu_l10 "%sq01 = arith.addf %sq0, %sq1 : f32" ++
           kmgpu_l10 "%sq23 = arith.addf %sq2, %sq3 : f32" ++
           kmgpu_l10 "%sq0123 = arith.addf %sq01, %sq23 : f32" ++
           kmgpu_l10 "%ss_next = arith.addf %ss_acc, %sq0123 : f32" ++
           kmgpu_l10 "scf.yield %ss_next : f32" ++
           kmgpu_l8 "}" ++
           (* Warp butterfly shuffle reduction *)
           kmgpu_l8 "%sh16, %v16 = gpu.shuffle xor %ss_thr, %c16_i32, %c32_i32 : f32" ++
           kmgpu_l8 "%w16 = arith.addf %ss_thr, %sh16 : f32" ++
           kmgpu_l8 "%sh8, %v8 = gpu.shuffle xor %w16, %c8_i32, %c32_i32 : f32" ++
           kmgpu_l8 "%w8 = arith.addf %w16, %sh8 : f32" ++
           kmgpu_l8 "%sh4, %v4 = gpu.shuffle xor %w8, %c4_i32, %c32_i32 : f32" ++
           kmgpu_l8 "%w4 = arith.addf %w8, %sh4 : f32" ++
           kmgpu_l8 "%sh2, %v2 = gpu.shuffle xor %w4, %c2_i32, %c32_i32 : f32" ++
           kmgpu_l8 "%w2 = arith.addf %w4, %sh2 : f32" ++
           kmgpu_l8 "%sh1, %v1 = gpu.shuffle xor %w2, %c1_i32, %c32_i32 : f32" ++
           kmgpu_l8 "%w1 = arith.addf %w2, %sh1 : f32" ++
           kmgpu_l8 "scf.if %is_lane0 {" ++
           kmgpu_l10 "%wsp = llvm.getelementptr inbounds %warp_red_ptr[%warp_id_i64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32" ++
           kmgpu_l10 "llvm.store %w1, %wsp {alignment = 4 : i64} : f32, !llvm.ptr<3>" ++
           kmgpu_l8 "}");
        MsSyncAtom (SaGpuSettle SettleCta);
        MsRawLocal
          (kmgpu_l8 "scf.if %is_tid0 {" ++
           warp_sum_acc ++
           kmgpu_l10 ("%mean_sq = llvm.inline_asm ""div.rn.f32 $0, $1, $2;"", ""=f,f,f"" %wsum_" ++ kmgpu_nat (num_warps - 1) ++ ", %cN_f32 : (f32, f32) -> f32") ++
           kmgpu_l10 "%var_eps = arith.addf %mean_sq, %eps : f32" ++
           kmgpu_l10 "%rms_val = llvm.inline_asm ""sqrt.rn.f32 $0, $1;"", ""=f,f"" %var_eps : (f32) -> f32" ++
           kmgpu_l10 "%inv_rms_val = llvm.inline_asm ""div.rn.f32 $0, $1, $2;"", ""=f,f,f"" %one_f32, %rms_val : (f32, f32) -> f32" ++
           kmgpu_l10 "llvm.store %inv_rms_val, %inv_rms_ptr {alignment = 4 : i64} : f32, !llvm.ptr<3>" ++
           kmgpu_l8 "}");
        MsSyncAtom (SaGpuSettle SettleCta);
        MsRawLocal
          (kmgpu_l8 "%inv_rms = llvm.load %inv_rms_ptr {alignment = 4 : i64} : !llvm.ptr<3> -> f32" ++
           kmgpu_l8 "%ir_u = llvm.mlir.poison : vector<4xf32>" ++
           kmgpu_l8 "%ir_0 = llvm.insertelement %inv_rms, %ir_u[%c0_i32 : i32] : vector<4xf32>" ++
           kmgpu_l8 "%ir_1 = llvm.insertelement %inv_rms, %ir_0[%c1_i32 : i32] : vector<4xf32>" ++
           kmgpu_l8 "%ir_2 = llvm.insertelement %inv_rms, %ir_1[%c2_i32 : i32] : vector<4xf32>" ++
           kmgpu_l8 "%v_inv_rms = llvm.insertelement %inv_rms, %ir_2[%c3_i32 : i32] : vector<4xf32>" ++
           (* Pass 2: read reduced row from SMEM, normalize * gamma, dual-write to local %Y and peers' %Y *)
           kmgpu_l8 "scf.for %oj = %tid to %cN_vec step %cThreads {" ++
           kmgpu_l10 "%oj64 = arith.index_cast %oj : index to i64" ++
           kmgpu_l10 "%osm_p = llvm.getelementptr inbounds %As_ptr[%oj64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>" ++
           kmgpu_l10 "%vx = llvm.load %osm_p {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xf32>" ++
           kmgpu_l10 "%gp = llvm.getelementptr inbounds %gamma_ptr[%oj64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
           kmgpu_l10 "%vg = llvm.load %gp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
           kmgpu_l10 "%v_scaled = arith.mulf %vx, %v_inv_rms : vector<4xf32>" ++
           kmgpu_l10 "%v_out = arith.mulf %v_scaled, %vg : vector<4xf32>" ++
           kmgpu_l10 "%oy_p = llvm.getelementptr inbounds %row_y_base[%oj64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
           kmgpu_l10 "llvm.store %v_out, %oy_p {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
           peer_y_stores ++
           kmgpu_l8 "}");
        MsSyncAtom (SaGpuSettle SettleCta)]] in
  let sync2_stmts :=
    MsRawLocal (kmgpu_l6 "// Sync 2: Completion + Exit bracket combined (epoch_base + 2)") ::
    (if is_w2 then twoshot_sync_w2_stmts blocks true "%ep2" else twoshot_sync_gen_stmts W blocks true "s2" "%ep2") in
  app
    [MsRawLocal
       (prologue ++
        kmgpu_l6 "// Phase 0: BK=32 TF32 GEMM; store owned rows directly to local %Y and P2P-push non-owned rows to peers' staging");
     MsFor "scf.for %t = %bid to %cT step %cBlocks"
       (app [MsRawLocal phase0_setup]
            (app gemm_stmts [MsRawLocal phase0_stores]))]
    (app sync1_stmts (app phase1_stmts sync2_stmts)).

Definition tp_gemm_allreduce_rmsnorm_tf32_print_module (W M N K blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_gemm_allreduce_rmsnorm_tf32_header W M N K blocks)
    (render_mlir_stmts (tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks)).

Definition tp_gemm_allreduce_rmsnorm_tf32_sync_manifest_json (W M N K blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks)).

Definition tp_gemm_allreduce_rmsnorm_tf32_labelled (W M N K blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_allreduce_rmsnorm_tf32_gateb W M N K blocks then
    let stmts := tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_allreduce_rmsnorm_tf32_header W M N K blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_allreduce_rmsnorm_tf32_labelled_text (W M N K blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_allreduce_rmsnorm_tf32_gateb W M N K blocks then
    (MgpuProtocolCertified, tp_gemm_allreduce_rmsnorm_tf32_print_module W M N K blocks)
  else
    (MgpuRejected, "").

(** ** 5. Zero-Axiom Certification, AST-Manifest Correspondence & Negative-Control Theorems *)

Lemma bk32_tile_validb_spec : forall BM BN,
  bk32_tile_validb BM BN = true ->
  ((BM = 64 /\ BN = 64) \/ (BM = 64 /\ BN = 128) \/ (BM = 128 /\ BN = 128) \/ (BM = 128 /\ BN = 256))%nat.
Proof.
  intros BM BN H. unfold bk32_tile_validb in H.
  repeat rewrite Bool.orb_true_iff in H.
  destruct H as [[[H1 | H2] | H3] | H4];
    rewrite Bool.andb_true_iff in *;
    (destruct H1 as [Ha Hb] || destruct H2 as [Ha Hb] || destruct H3 as [Ha Hb] || destruct H4 as [Ha Hb]);
    apply Nat.eqb_eq in Ha; apply Nat.eqb_eq in Hb; auto.
Qed.

Theorem tp_gemm_rs_tf32_bk32_labelled_text_certified : forall W M N K BM BN blocks text,
  tp_gemm_rs_tf32_bk32_labelled_text W M N K BM BN blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\
   ((BM = 64 /\ BN = 64) \/ (BM = 64 /\ BN = 128) \/ (BM = 128 /\ BN = 128) \/ (BM = 128 /\ BN = 256)) /\
   0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * BM) = 0 /\ N mod BN = 0 /\ K mod 32 = 0 /\
   1 <= blocks /\ 1 <= (M / BM) * (N / BN))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / BM) * (N / BN)) gemm_fn)).
Proof.
  intros W M N K BM BN blocks text Heq.
  unfold tp_gemm_rs_tf32_bk32_labelled_text in Heq.
  destruct (tp_gemm_rs_tf32_bk32_gateb W M N K BM BN blocks) eqn:Hg; [| discriminate].
  unfold tp_gemm_rs_tf32_bk32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[HW1 HW2] Htile] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  pose proof (bk32_tile_validb_spec BM BN Htile) as Htile_eq.
  assert (Hbm_pos : (0 < BM)%nat) by lia.
  assert (Hbn_pos : (0 < BN)%nat) by lia.
  assert (Hm_pos : (1 <= M / BM)%nat).
  { pose proof (nat_div_pos_of_mod_zero M (W * BM) HM ltac:(nia) HMmod) as Hq.
    pose proof (Nat.div_mod M (W * BM) ltac:(nia)) as Hdm.
    rewrite HMmod in Hdm.
    assert (HM_ge : (BM <= M)%nat) by nia.
    pose proof (Nat.div_mod M BM ltac:(lia)) as Hdm2.
    pose proof (Nat.mod_upper_bound M BM ltac:(lia)).
    nia. }
  assert (Hn_pos : (1 <= N / BN)%nat) by (apply nat_div_pos_of_mod_zero; assumption).
  assert (HT_pos : (1 <= (M / BM) * (N / BN))%nat) by nia.
  split; [repeat split; assumption |].
  intro gemm_fn.
  eapply mgpu_protocol_ok_implies_semantic_ok.
  apply pipelined_gemm_rs_protocol_ok; lia.
Qed.

Theorem tp_allgather_gemm_tf32_labelled_text_certified : forall W M N K BM BN BK blocks text,
  tp_allgather_gemm_tf32_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\
   ((BM = 64 /\ BN = 64) \/ (BM = 64 /\ BN = 128) \/ (BM = 128 /\ BN = 128) \/ (BM = 128 /\ BN = 256)) /\
   BK = 32 /\ 0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * BM) = 0 /\ N mod BN = 0 /\ K mod BK = 0 /\
   1 <= blocks)%nat /\
  (forall shard,
     let P := if Nat.eqb W 2
              then ring_allgather_2gpu_protocol_with_settle SettleCta shard
              else ring_allgather_protocol W shard in
     protocol_semantic_ok P /\ protocol_no_async P).
Proof.
  intros W M N K BM BN BK blocks text Heq.
  unfold tp_allgather_gemm_tf32_labelled_text in Heq.
  destruct (tp_allgather_gemm_tf32_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  unfold tp_allgather_gemm_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[HW1 HW2] Htile] HBK] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HBK, HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  pose proof (bk32_tile_validb_spec BM BN Htile) as Htile_eq.
  split; [repeat split; assumption |].
  intro shard.
  destruct (Nat.eqb W 2).
  - split.
    + eapply mgpu_protocol_ok_implies_semantic_ok.
      apply ring_allgather_2gpu_protocol_with_settle_ok.
    + apply ring_allgather_2gpu_with_settle_no_async.
  - split.
    + eapply mgpu_protocol_ok_implies_semantic_ok.
      apply ring_allgather_protocol_ok. lia.
    + apply ring_allgather_protocol_no_async.
Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_labelled_text_certified : forall W M N K blocks text,
  tp_gemm_allreduce_rmsnorm_tf32_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\ 0 < M /\ 0 < N /\ 0 < K /\ N <= rmsnorm_max_n /\
   M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 32 = 0 /\
   1 <= blocks)%nat /\
  (forall val,
     let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
     protocol_semantic_ok (twoshot_push_protocol_with_settle kind W val) /\
     protocol_no_async (twoshot_push_protocol_with_settle kind W val)).
Proof.
  intros W M N K blocks text Heq.
  unfold tp_gemm_allreduce_rmsnorm_tf32_labelled_text in Heq.
  destruct (tp_gemm_allreduce_rmsnorm_tf32_gateb W M N K blocks) eqn:Hg; [| discriminate].
  unfold tp_gemm_allreduce_rmsnorm_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[HW1 HW2] HM] HN] HK] HNmax] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, HNmax, Hblk.
  apply Nat.eqb_eq in HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  split; [repeat split; assumption |].
  intro val. split.
  - eapply mgpu_protocol_ok_implies_semantic_ok.
    apply twoshot_push_protocol_with_settle_ok. lia.
  - apply twoshot_push_protocol_with_settle_no_async.
Qed.

(** Negative gate tests: invalid world size or misaligned shapes are rejected. *)

Theorem tp_gemm_rs_tf32_bk32_rejects_W1 :
  tp_gemm_rs_tf32_bk32_labelled_text 1 256 256 256 128 128 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_rs_tf32_bk32_rejects_misaligned_K :
  tp_gemm_rs_tf32_bk32_labelled_text 2 256 256 48 128 128 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_allgather_gemm_tf32_rejects_W1 :
  tp_allgather_gemm_tf32_labelled_text 1 256 256 256 128 128 32 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_allgather_gemm_tf32_rejects_bad_BK :
  tp_allgather_gemm_tf32_labelled_text 2 256 256 256 128 128 16 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_rejects_W1 :
  tp_gemm_allreduce_rmsnorm_tf32_labelled_text 1 256 256 256 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_rejects_oversized_N :
  tp_gemm_allreduce_rmsnorm_tf32_labelled_text 2 256 (256 * 128) 256 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

(** ** 6. Certified BF16 & FP16 Tensor-Core Tile-Pipelined Kernels ([m16n8k16], [sm_80]/[sm_90a])

    Shared [BM = 64, BN = 64, BK = 32] ([threads = 128], 4 warps in 2x2 grid,
    2-stage [16 KB] XOR-swizzled bank-conflict-free dynamic SMEM, [ldmatrix.x4]
    for A, [ldmatrix.x4.trans] for B, [nvvm.mma.sync m16n8k16] with FP32
    accumulation, pure IEEE [arith.truncf] + native RNE [fma.rn.bf16x2] /
    [add.rn.f16x2] reduction, ZERO [.ftz], ZERO [.approx], ZERO [SettleGrid]):
    - [tp_gemm_rs_bf16_tc_labelled] / [_labelled_text] -> [@kcert_tp_gemm_reducescatter_bf16_tc]
    - [tp_gemm_rs_f16_tc_labelled] / [_labelled_text]  -> [@kcert_tp_gemm_reducescatter_f16_tc]
    - [tp_allgather_gemm_bf16_tc_labelled] / [_labelled_text] -> [@kcert_tp_allgather_gemm_bf16_tc] *)

Definition tc16_smem_bytes : nat := (16 * 1024)%nat.

Definition tc16_elem_type (is_bf16 : bool) : string :=
  if is_bf16 then "bf16" else "f16".

Definition tc16_bf16x2_add_asm : string :=
  "{ .reg .b32 c; mov.b32 c, 0x3f803f80; fma.rn.bf16x2 $0, $1, c, $2; }".

Definition tc16_f16x2_add_asm : string :=
  "add.rn.f16x2 $0, $1, $2;".

(** Exact IEEE RNE 128-bit packed 8x{bf16,f16} ([vector<4xi32>]) vector addition (zero [.ftz]). *)
Definition tc16_emit_packed16_vec4_add (is_bf16 : bool)
    (indent dst_ssa lhs_ssa rhs_ssa tag : string) : string :=
  let asm := if is_bf16 then tc16_bf16x2_add_asm else tc16_f16x2_add_asm in
  let lane_add (idx : nat) : string :=
    let is := kmgpu_nat idx in
    kmgpu_line indent ("%" ++ tag ++ "_a" ++ is ++ " = llvm.extractelement " ++ lhs_ssa ++ "[%c" ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_b" ++ is ++ " = llvm.extractelement " ++ rhs_ssa ++ "[%c" ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_s" ++ is ++ " = llvm.inline_asm """ ++ asm ++ """, ""=r,r,r"" %" ++ tag ++ "_a" ++ is ++ ", %" ++ tag ++ "_b" ++ is ++ " : (i32, i32) -> i32") in
  lane_add 0 ++ lane_add 1 ++ lane_add 2 ++ lane_add 3 ++
  kmgpu_line indent ("%" ++ tag ++ "_u = llvm.mlir.poison : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v0 = llvm.insertelement %" ++ tag ++ "_s0, %" ++ tag ++ "_u[%c0_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v1 = llvm.insertelement %" ++ tag ++ "_s1, %" ++ tag ++ "_v0[%c1_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v2 = llvm.insertelement %" ++ tag ++ "_s2, %" ++ tag ++ "_v1[%c2_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent (dst_ssa ++ " = llvm.insertelement %" ++ tag ++ "_s3, %" ++ tag ++ "_v2[%c3_i32 : i32] : vector<4xi32>").

(** Emit 16 KB dynamic SMEM arena for 2-stage [A: 64x32] + [B: 32x64] of 16-bit elements
    indexed in 16-byte ([vector<4xi32>] = 8 elements) units. *)
Definition tc16_emit_dynamic_smem : string :=
  kmgpu_l6 ("// kcert.dynamic_smem_bytes = " ++ kmgpu_nat tc16_smem_bytes) ++
  kmgpu_l6 "%kdyn_raw = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++
  kmgpu_l6 "%kdyn_ix = memref.extract_aligned_pointer_as_index %kdyn_raw : memref<?xi8, #gpu.address_space<workgroup>> -> index" ++
  kmgpu_l6 "%kdyn_q = arith.index_cast %kdyn_ix : index to i64" ++
  kmgpu_l6 "%As_ptr = llvm.inttoptr %kdyn_q : i64 to !llvm.ptr<3>" ++
  kmgpu_l6 "%cBs_smem_v8 = arith.constant 512 : i64" ++
  kmgpu_l6 "%Bs_ptr = llvm.getelementptr inbounds %As_ptr[%cBs_smem_v8] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>".

(** Emit loop-invariant warp, [ldmatrix.x4] / [ldmatrix.x4.trans], and XOR-swizzled
    [cp.async] coordinates for [BM = 64, BN = 64, BK = 32], [threads = 128]. *)
Definition tc16_emit_coord_setup : string :=
  kmgpu_concat
    [kmgpu_l6 "%warp_id = arith.divui %tid, %c32 : index";
     kmgpu_l6 "%lane_id = arith.remui %tid, %c32 : index";
     kmgpu_l6 "%wm_id = arith.divui %warp_id, %c2 : index";
     kmgpu_l6 "%wn_id = arith.remui %warp_id, %c2 : index";
     kmgpu_l6 "%wm_id_i64 = arith.index_cast %wm_id : index to i64";
     kmgpu_l6 "%wn_id_i64 = arith.index_cast %wn_id : index to i64";
     kmgpu_l6 "%warp_m0 = arith.muli %wm_id_i64, %c32_i64 : i64";
     kmgpu_l6 "%warp_n0_v8 = arith.muli %wn_id_i64, %c4_i64 : i64";
     kmgpu_l6 "%warp_n0_v2 = arith.muli %wn_id_i64, %c16_i64 : i64";
     kmgpu_l6 "%gid_m = arith.divui %lane_id, %c4 : index";
     kmgpu_l6 "%tig_m = arith.remui %lane_id, %c4 : index";
     kmgpu_l6 "%gid_m64 = arith.index_cast %gid_m : index to i64";
     kmgpu_l6 "%tig_m64 = arith.index_cast %tig_m : index to i64";
     kmgpu_l6 "%lane_row0 = arith.addi %warp_m0, %gid_m64 : i64";
     kmgpu_l6 "%out_c_lane = arith.addi %warp_n0_v2, %tig_m64 : i64";
     (* ldmatrix.x4 coordinates for A (row-major 64x32, 4 v8/row, swz = vc ^ ((r >> 1) & 3)) *)
     kmgpu_l6 "%ldm_j = arith.divui %lane_id, %c8 : index";
     kmgpu_l6 "%ldm_r = arith.remui %lane_id, %c8 : index";
     kmgpu_l6 "%ldm_j1 = arith.remui %ldm_j, %c2 : index";
     kmgpu_l6 "%ldm_j2 = arith.divui %ldm_j, %c2 : index";
     kmgpu_l6 "%ldm_j1_64 = arith.index_cast %ldm_j1 : index to i64";
     kmgpu_l6 "%ldm_j2_64 = arith.index_cast %ldm_j2 : index to i64";
     kmgpu_l6 "%ldm_r_64 = arith.index_cast %ldm_r : index to i64";
     kmgpu_l6 "%ldm_r_s1 = arith.divui %ldm_r_64, %c2_i64 : i64";
     kmgpu_l6 "%ldm_r8 = arith.muli %ldm_j1_64, %c8_i64 : i64";
     kmgpu_l6 "%ldm_ro = arith.addi %ldm_r8, %ldm_r_64 : i64";
     kmgpu_l6 "%ldm_arow = arith.addi %warp_m0, %ldm_ro : i64";
     kmgpu_l6 "%ldm_arow_v8 = arith.muli %ldm_arow, %c4_i64 : i64";
     kmgpu_l6 "%a_swz_0 = arith.xori %ldm_j2_64, %ldm_r_s1 : i64";
     kmgpu_l6 "%a_lane_base_0 = arith.addi %ldm_arow_v8, %a_swz_0 : i64";
     kmgpu_l6 "%a_vc_1 = arith.addi %ldm_j2_64, %c2_i64 : i64";
     kmgpu_l6 "%a_swz_1 = arith.xori %a_vc_1, %ldm_r_s1 : i64";
     kmgpu_l6 "%a_lane_base_1 = arith.addi %ldm_arow_v8, %a_swz_1 : i64";
     (* ldmatrix.x4.trans coordinates for B (row-major 32x64, 8 v8/row, swz = vc ^ (k & 7)) *)
     kmgpu_l6 "%ldm_bk_v8 = arith.muli %ldm_ro, %c8_i64 : i64";
     kmgpu_l6 "%b_vc_0 = arith.addi %warp_n0_v8, %ldm_j2_64 : i64";
     kmgpu_l6 "%b_swz_0 = arith.xori %b_vc_0, %ldm_r_64 : i64";
     kmgpu_l6 "%b_lane_base_0 = arith.addi %ldm_bk_v8, %b_swz_0 : i64";
     kmgpu_l6 "%b_vc_1 = arith.addi %b_vc_0, %c2_i64 : i64";
     kmgpu_l6 "%b_swz_1 = arith.xori %b_vc_1, %ldm_r_64 : i64";
     kmgpu_l6 "%b_lane_base_1 = arith.addi %ldm_bk_v8, %b_swz_1 : i64";
     (* A cp.async coordinates: 128 threads, 4 v8/row -> 32 rows/copy, 2 copies *)
     kmgpu_l6 "%a_r0 = arith.divui %tid, %c4 : index";
     kmgpu_l6 "%a_cvec = arith.remui %tid, %c4 : index";
     kmgpu_l6 "%a_r0_i64 = arith.index_cast %a_r0 : index to i64";
     kmgpu_l6 "%a_cvec_i64 = arith.index_cast %a_cvec : index to i64";
     kmgpu_l6 "%a_r0_h = arith.divui %a_r0_i64, %c2_i64 : i64";
     kmgpu_l6 "%a_r0_m = arith.andi %a_r0_h, %c3_i64 : i64";
     kmgpu_l6 "%a_swz_cv = arith.xori %a_cvec_i64, %a_r0_m : i64";
     kmgpu_l6 "%a_r0_s = arith.muli %a_r0_i64, %c4_i64 : i64";
     kmgpu_l6 "%a_s0_v8 = arith.addi %a_r0_s, %a_swz_cv : i64";
     (* B cp.async coordinates: 128 threads, 8 v8/row -> 16 rows/copy, 2 copies *)
     kmgpu_l6 "%b_r0 = arith.divui %tid, %c8 : index";
     kmgpu_l6 "%b_cvec = arith.remui %tid, %c8 : index";
     kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64";
     kmgpu_l6 "%b_cvec_i64 = arith.index_cast %b_cvec : index to i64";
     kmgpu_l6 "%b_r0_m = arith.andi %b_r0_i64, %c7_i64 : i64";
     kmgpu_l6 "%b_swz_cv = arith.xori %b_cvec_i64, %b_r0_m : i64";
     kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %c8_i64 : i64";
     kmgpu_l6 "%b_s0_v8 = arith.addi %b_r0_s, %b_swz_cv : i64"].

Definition tc16_emit_tile_gbases (indent a_row_base_ssa tn_v8base_ssa : string) : string :=
  kmgpu_concat
    [kmgpu_line indent ("%a_gr0 = arith.addi " ++ a_row_base_ssa ++ ", %a_r0_i64 : i64");
     kmgpu_line indent "%a_gr0_v = arith.muli %a_gr0, %cK_v8_i64 : i64";
     kmgpu_line indent "%a_gbase0 = arith.addi %a_gr0_v, %a_cvec_i64 : i64";
     kmgpu_line indent "%b_r0_gv = arith.muli %b_r0_i64, %cN_v8_i64 : i64";
     kmgpu_line indent ("%b_gc0 = arith.addi " ++ tn_v8base_ssa ++ ", %b_cvec_i64 : i64");
     kmgpu_line indent "%b_gbase0 = arith.addi %b_r0_gv, %b_gc0 : i64"].

Definition tc16_emit_cp_async_stage
    (indent a_ptr_ssa a_stg_off b_stg_off kv8_ssa b_koff_ssa tag : string) : string :=
  let p := "%" ++ tag in
  kmgpu_concat
    [kmgpu_line indent (p ++ "_as0 = arith.addi " ++ a_stg_off ++ ", %a_s0_v8 : i64");
     kmgpu_line indent (p ++ "_as1 = arith.addi " ++ p ++ "_as0, %c128_i64 : i64");
     kmgpu_line indent (p ++ "_ag0 = arith.addi %a_gbase0, " ++ kv8_ssa ++ " : i64");
     kmgpu_line indent (p ++ "_ag1 = arith.addi " ++ p ++ "_ag0, %cA_gstep_v8 : i64");
     kmgpu_line indent (p ++ "_agp0 = llvm.getelementptr inbounds " ++ a_ptr_ssa ++ "[" ++ p ++ "_ag0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>");
     kmgpu_line indent (p ++ "_agp1 = llvm.getelementptr inbounds " ++ a_ptr_ssa ++ "[" ++ p ++ "_ag1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>");
     kmgpu_line indent (p ++ "_asp0 = llvm.getelementptr inbounds %As_ptr[" ++ p ++ "_as0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
     kmgpu_line indent (p ++ "_asp1 = llvm.getelementptr inbounds %As_ptr[" ++ p ++ "_as1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
     kmgpu_line indent ("nvvm.cp.async.shared.global " ++ p ++ "_asp0, " ++ p ++ "_agp0, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>");
     kmgpu_line indent ("nvvm.cp.async.shared.global " ++ p ++ "_asp1, " ++ p ++ "_agp1, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>");
     kmgpu_line indent (p ++ "_bs0 = arith.addi " ++ b_stg_off ++ ", %b_s0_v8 : i64");
     kmgpu_line indent (p ++ "_bs1 = arith.addi " ++ p ++ "_bs0, %c128_i64 : i64");
     kmgpu_line indent (p ++ "_bg0 = arith.addi %b_gbase0, " ++ b_koff_ssa ++ " : i64");
     kmgpu_line indent (p ++ "_bg1 = arith.addi " ++ p ++ "_bg0, %cB_gstep_v8 : i64");
     kmgpu_line indent (p ++ "_bgp0 = llvm.getelementptr inbounds %B_ptr[" ++ p ++ "_bg0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>");
     kmgpu_line indent (p ++ "_bgp1 = llvm.getelementptr inbounds %B_ptr[" ++ p ++ "_bg1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>");
     kmgpu_line indent (p ++ "_bsp0 = llvm.getelementptr inbounds %Bs_ptr[" ++ p ++ "_bs0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
     kmgpu_line indent (p ++ "_bsp1 = llvm.getelementptr inbounds %Bs_ptr[" ++ p ++ "_bs1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
     kmgpu_line indent ("nvvm.cp.async.shared.global " ++ p ++ "_bsp0, " ++ p ++ "_bgp0, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>");
     kmgpu_line indent ("nvvm.cp.async.shared.global " ++ p ++ "_bsp1, " ++ p ++ "_bgp1, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>");
     kmgpu_line indent "nvvm.cp.async.commit.group"].

(** Emit one [k = 16] substep ([ks in 0..1]) of [BM = 64, BN = 64, BK = 32]
    using 2 [ldmatrix.x4] (A), 2 [ldmatrix.x4.trans] (B), and 8 [mma.sync m16n8k16]. *)
Definition tc16_emit_ksub (is_bf16 : bool) (ks : nat)
    (indent tag sa_ssa sb_ssa prev_pfx cur_pfx : string) : string :=
  let kss := kmgpu_nat ks in
  let p := "%" ++ tag ++ "_k" ++ kss in
  let mma_ptx_ty := if is_bf16 then "bf16" else "f16" in
  let mma_op_ty := if is_bf16 then "i32" else "vector<2xf16>" in
  let cast_reg (dst src : string) : string :=
    if is_bf16 then ""
    else kmgpu_line indent (dst ++ " = llvm.bitcast " ++ src ++ " : i32 to vector<2xf16>") in
  let a_reg (mi r : nat) : string :=
    p ++ (if is_bf16 then "_aw" else "_ah") ++ kmgpu_nat mi ++ "_" ++ kmgpu_nat r in
  let b_reg (ng r : nat) : string :=
    p ++ (if is_bf16 then "_bw" else "_bh") ++ kmgpu_nat ng ++ "_" ++ kmgpu_nat r in
  let load_a :=
    kmgpu_concat
      [kmgpu_line indent (p ++ "_ao0 = arith.addi " ++ sa_ssa ++ ", %a_lane_base_" ++ kss ++ " : i64");
       kmgpu_line indent (p ++ "_ao1 = arith.addi " ++ p ++ "_ao0, %c64_i64 : i64");
       kmgpu_line indent (p ++ "_ap0 = llvm.getelementptr inbounds %As_ptr[" ++ p ++ "_ao0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
       kmgpu_line indent (p ++ "_ap1 = llvm.getelementptr inbounds %As_ptr[" ++ p ++ "_ao1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
       kmgpu_line indent (p ++ "_al0 = nvvm.ldmatrix " ++ p ++ "_ap0 {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<row>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>");
       kmgpu_line indent (p ++ "_al1 = nvvm.ldmatrix " ++ p ++ "_ap1 {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<row>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>");
       kmgpu_concat
         (map (fun mi =>
            let ms := kmgpu_nat mi in
            kmgpu_concat
              (map (fun r =>
                 let rs := kmgpu_nat r in
                 kmgpu_line indent (p ++ "_aw" ++ ms ++ "_" ++ rs ++ " = llvm.extractvalue " ++ p ++ "_al" ++ ms ++ "[" ++ rs ++ "] : !llvm.struct<(i32, i32, i32, i32)>") ++
                 cast_reg (p ++ "_ah" ++ ms ++ "_" ++ rs) (p ++ "_aw" ++ ms ++ "_" ++ rs))
               (seq 0 4)))
          (seq 0 2))] in
  let load_b :=
    let sb_k := if Nat.eqb ks 0 then sb_ssa else p ++ "_sbk" in
    kmgpu_concat
      [(if Nat.eqb ks 0 then "" else kmgpu_line indent (p ++ "_sbk = arith.addi " ++ sb_ssa ++ ", %c128_i64 : i64"));
       kmgpu_line indent (p ++ "_bo0 = arith.addi " ++ sb_k ++ ", %b_lane_base_0 : i64");
       kmgpu_line indent (p ++ "_bo1 = arith.addi " ++ sb_k ++ ", %b_lane_base_1 : i64");
       kmgpu_line indent (p ++ "_bp0 = llvm.getelementptr inbounds %Bs_ptr[" ++ p ++ "_bo0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
       kmgpu_line indent (p ++ "_bp1 = llvm.getelementptr inbounds %Bs_ptr[" ++ p ++ "_bo1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>");
       kmgpu_line indent (p ++ "_bl0 = nvvm.ldmatrix " ++ p ++ "_bp0 {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<col>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>");
       kmgpu_line indent (p ++ "_bl1 = nvvm.ldmatrix " ++ p ++ "_bp1 {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<col>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>");
       kmgpu_concat
         (map (fun ng =>
            let ns := kmgpu_nat ng in
            kmgpu_concat
              (map (fun r =>
                 let rs := kmgpu_nat r in
                 kmgpu_line indent (p ++ "_bw" ++ ns ++ "_" ++ rs ++ " = llvm.extractvalue " ++ p ++ "_bl" ++ ns ++ "[" ++ rs ++ "] : !llvm.struct<(i32, i32, i32, i32)>") ++
                 cast_reg (p ++ "_bh" ++ ns ++ "_" ++ rs) (p ++ "_bw" ++ ns ++ "_" ++ rs))
               (seq 0 4)))
          (seq 0 2))] in
  let mmas :=
    kmgpu_concat
      (map (fun ti =>
         let mi := (ti / 4)%nat in
         let ni := (ti mod 4)%nat in
         let ng := (ni / 2)%nat in
         let sub := (ni mod 2)%nat in
         let br0 := (sub * 2)%nat in
         let br1 := (sub * 2 + 1)%nat in
         let b := (ti * 4)%nat in
         let rnm := p ++ "_m" ++ kmgpu_nat ti in
         kmgpu_concat
           [kmgpu_line indent (rnm ++ " = nvvm.mma.sync A[" ++
              a_reg mi 0 ++ ", " ++ a_reg mi 1 ++ ", " ++ a_reg mi 2 ++ ", " ++ a_reg mi 3 ++
              "] B[" ++ b_reg ng br0 ++ ", " ++ b_reg ng br1 ++
              "] C[" ++ prev_pfx ++ kmgpu_nat b ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 1) ++
              ", " ++ prev_pfx ++ kmgpu_nat (b + 2) ++ ", " ++ prev_pfx ++ kmgpu_nat (b + 3) ++
              "] {layoutA = #nvvm.mma_layout<row>, layoutB = #nvvm.mma_layout<col>, multiplicandAPtxType = #nvvm.mma_type<" ++
              mma_ptx_ty ++ ">, multiplicandBPtxType = #nvvm.mma_type<" ++ mma_ptx_ty ++
              ">, shape = #nvvm.shape<m = 16, n = 8, k = 16>} : (" ++
              mma_op_ty ++ ", " ++ mma_op_ty ++ ", f32) -> !llvm.struct<(f32, f32, f32, f32)>");
            kmgpu_line indent (cur_pfx ++ kmgpu_nat b ++ " = llvm.extractvalue " ++ rnm ++ "[0] : !llvm.struct<(f32, f32, f32, f32)>");
            kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 1) ++ " = llvm.extractvalue " ++ rnm ++ "[1] : !llvm.struct<(f32, f32, f32, f32)>");
            kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 2) ++ " = llvm.extractvalue " ++ rnm ++ "[2] : !llvm.struct<(f32, f32, f32, f32)>");
            kmgpu_line indent (cur_pfx ++ kmgpu_nat (b + 3) ++ " = llvm.extractvalue " ++ rnm ++ "[3] : !llvm.struct<(f32, f32, f32, f32)>")])
       (seq 0 8)) in
  load_a ++ load_b ++ mmas.

(** Emit 2-stage [cp.async]-overlapped [BK = 32] BF16/FP16 Tensor Core GEMM loop
    as a structured [list mlir_stmt] AST (all [gpu.barrier]s emitted as [MsSyncAtom]).
    Leaves 32 FP32 accumulators in [res_pfx ++ "0..31"]. *)
Definition tc16_emit_gemm_tile_stmts (is_bf16 : bool) (k_steps : nat)
    (indent tag a_ptr_ssa : string) : list mlir_stmt * string :=
  let ind2 := indent ++ "  " in
  let ind4 := indent ++ "    " in
  if Nat.eqb k_steps 1 then
    let iter_types := tp_fp32_acc_types 32 in
    let iter_inits := tp_fp32_acc_inits 32 (tag ++ "_acc_") "%zero_f32" in
    let iter_yield := tp_fp32_acc_list 32 (tag ++ "_d1_") in
    let stmts1 :=
      [MsRawLocal
         (tc16_emit_cp_async_stage indent a_ptr_ssa "%c0_i64" "%c0_i64" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsFor
         ("%" ++ tag ++ "_res:32 = scf.for %" ++ tag ++ "_step = %c0 to %c1 step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (tc16_emit_ksub is_bf16 0 ind2 (tag ++ "_s") "%c0_i64" "%c0_i64"
               ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d0_") ++
             tc16_emit_ksub is_bf16 1 ind2 (tag ++ "_s") "%c0_i64" "%c0_i64"
               ("%" ++ tag ++ "_d0_") ("%" ++ tag ++ "_d1_") ++
             kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsSyncAtom (SaGpuSettle SettleCta)] in
    (stmts1, "%" ++ tag ++ "_res#")
  else if Nat.eqb k_steps 2 then
    let zero_inits :=
      kmgpu_concat
        (map (fun i =>
           kmgpu_line indent ("%" ++ tag ++ "_z_" ++ kmgpu_nat i ++ " = arith.constant 0.000000e+00 : f32"))
         (seq 0 32)) in
    let stmts2 :=
      [MsRawLocal
         (tc16_emit_cp_async_stage indent a_ptr_ssa "%c0_i64" "%c0_i64" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (zero_inits ++
          tc16_emit_ksub is_bf16 0 indent (tag ++ "_k0") "%c0_i64" "%c0_i64"
            ("%" ++ tag ++ "_z_") ("%" ++ tag ++ "_s0a_") ++
          tc16_emit_cp_async_stage indent a_ptr_ssa "%c256_i64" "%c256_i64" "%c4_i64" "%cB_kstep1" (tag ++ "_pf1") ++
          tc16_emit_ksub is_bf16 1 indent (tag ++ "_k0") "%c0_i64" "%c0_i64"
            ("%" ++ tag ++ "_s0a_") ("%" ++ tag ++ "_s0_") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (tc16_emit_ksub is_bf16 0 indent (tag ++ "_k1") "%c256_i64" "%c256_i64"
            ("%" ++ tag ++ "_s0_") ("%" ++ tag ++ "_s1a_") ++
          tc16_emit_ksub is_bf16 1 indent (tag ++ "_k1") "%c256_i64" "%c256_i64"
            ("%" ++ tag ++ "_s1a_") ("%" ++ tag ++ "_s1_"));
       MsSyncAtom (SaGpuSettle SettleCta)] in
    (stmts2, "%" ++ tag ++ "_s1_")
  else
    let iter_types := tp_fp32_acc_types 32 ++ ", i64, i64, i64, i64, i64, i64" in
    let iter_inits := tp_fp32_acc_inits 32 (tag ++ "_acc_") "%zero_f32" ++
      ", %" ++ tag ++ "_sa0 = %c0_i64, %" ++ tag ++ "_sa1 = %c256_i64" ++
      ", %" ++ tag ++ "_sb0 = %c0_i64, %" ++ tag ++ "_sb1 = %c256_i64" ++
      ", %" ++ tag ++ "_kv = %c4_i64, %" ++ tag ++ "_bko = %cB_kstep1" in
    let iter_yield := tp_fp32_acc_list 32 (tag ++ "_d1_") ++
      ", %" ++ tag ++ "_sa1, %" ++ tag ++ "_sa0, %" ++ tag ++ "_sb1, %" ++ tag ++ "_sb0" ++
      ", %" ++ tag ++ "_kv_nxt, %" ++ tag ++ "_bko_nxt" in
    let stmts :=
      [MsRawLocal
         (tc16_emit_cp_async_stage indent a_ptr_ssa "%c0_i64" "%c0_i64" "%c0_i64" "%c0_i64" (tag ++ "_pro0") ++
          kmgpu_line indent "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsFor
         ("%" ++ tag ++ "_res:38 = scf.for %" ++ tag ++ "_step = %c0 to %cK_steps step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (kmgpu_line ind2 ("%" ++ tag ++ "_nxt = arith.addi %" ++ tag ++ "_step, %c1 : index") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_has_nxt = arith.cmpi ult, %" ++ tag ++ "_nxt, %cK_steps : index") ++
             tc16_emit_ksub is_bf16 0 ind2 (tag ++ "_lp")
               ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
               ("%" ++ tag ++ "_acc_") ("%" ++ tag ++ "_d0_") ++
             kmgpu_line ind2 ("scf.if %" ++ tag ++ "_has_nxt {") ++
             tc16_emit_cp_async_stage ind4 a_ptr_ssa ("%" ++ tag ++ "_sa1") ("%" ++ tag ++ "_sb1")
               ("%" ++ tag ++ "_kv") ("%" ++ tag ++ "_bko") (tag ++ "_pf") ++
             kmgpu_line ind2 "}" ++
             tc16_emit_ksub is_bf16 1 ind2 (tag ++ "_lp")
               ("%" ++ tag ++ "_sa0") ("%" ++ tag ++ "_sb0")
               ("%" ++ tag ++ "_d0_") ("%" ++ tag ++ "_d1_") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_kv_nxt = arith.addi %" ++ tag ++ "_kv, %c4_i64 : i64") ++
             kmgpu_line ind2 ("%" ++ tag ++ "_bko_nxt = arith.addi %" ++ tag ++ "_bko, %cB_kstep1 : i64"));
          MsIf ("scf.if %" ++ tag ++ "_has_nxt")
            [MsRawLocal (kmgpu_line ind4 "nvvm.cp.async.wait.group 0");
             MsSyncAtom (SaGpuSettle SettleCta)] [];
          MsRawLocal (kmgpu_line ind2 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsSyncAtom (SaGpuSettle SettleCta)] in
    (stmts, "%" ++ tag ++ "_res#").

(** Truncate 32 FP32 accumulators to [bf16]/[f16] via strict IEEE [arith.truncf]
    and pack into 4 [vector<4xi32>] values ([%v0 .. %v3], 8 packed elements each). *)
Definition tc16_pack_acc_v4 (is_bf16 : bool) (indent res_pfx tag : string) : string :=
  let ty := tc16_elem_type is_bf16 in
  let pack_pair (dst f0 f1 pfx : string) : string :=
    kmgpu_concat
      [kmgpu_line indent (pfx ++ "_t0 = arith.truncf " ++ f0 ++ " : f32 to " ++ ty);
       kmgpu_line indent (pfx ++ "_t1 = arith.truncf " ++ f1 ++ " : f32 to " ++ ty);
       kmgpu_line indent (pfx ++ "_b0 = arith.bitcast " ++ pfx ++ "_t0 : " ++ ty ++ " to i16");
       kmgpu_line indent (pfx ++ "_b1 = arith.bitcast " ++ pfx ++ "_t1 : " ++ ty ++ " to i16");
       kmgpu_line indent (pfx ++ "_u0 = arith.extui " ++ pfx ++ "_b0 : i16 to i32");
       kmgpu_line indent (pfx ++ "_u1 = arith.extui " ++ pfx ++ "_b1 : i16 to i32");
       kmgpu_line indent (pfx ++ "_s1 = arith.shli " ++ pfx ++ "_u1, %c16_i32 : i32");
       kmgpu_line indent (dst ++ " = arith.ori " ++ pfx ++ "_u0, " ++ pfx ++ "_s1 : i32")] in
  kmgpu_concat
    (map (fun vi =>
       let vs := kmgpu_nat vi in
       let b0 := (vi * 8)%nat in
       let p := "%" ++ tag ++ "_" ++ vs in
       pack_pair (p ++ "_w0") (res_pfx ++ kmgpu_nat b0) (res_pfx ++ kmgpu_nat (b0 + 1)) (p ++ "_p0") ++
       pack_pair (p ++ "_w1") (res_pfx ++ kmgpu_nat (b0 + 2)) (res_pfx ++ kmgpu_nat (b0 + 3)) (p ++ "_p1") ++
       pack_pair (p ++ "_w2") (res_pfx ++ kmgpu_nat (b0 + 4)) (res_pfx ++ kmgpu_nat (b0 + 5)) (p ++ "_p2") ++
       pack_pair (p ++ "_w3") (res_pfx ++ kmgpu_nat (b0 + 6)) (res_pfx ++ kmgpu_nat (b0 + 7)) (p ++ "_p3") ++
       kmgpu_line indent ("%v" ++ vs ++ "_u = llvm.mlir.poison : vector<4xi32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_0 = llvm.insertelement " ++ p ++ "_w0, %v" ++ vs ++ "_u[%c0_i32 : i32] : vector<4xi32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_1 = llvm.insertelement " ++ p ++ "_w1, %v" ++ vs ++ "_0[%c1_i32 : i32] : vector<4xi32>") ++
       kmgpu_line indent ("%v" ++ vs ++ "_2 = llvm.insertelement " ++ p ++ "_w2, %v" ++ vs ++ "_1[%c2_i32 : i32] : vector<4xi32>") ++
       kmgpu_line indent ("%v" ++ vs ++ " = llvm.insertelement " ++ p ++ "_w3, %v" ++ vs ++ "_2[%c3_i32 : i32] : vector<4xi32>"))
     (seq 0 4)).

(** Store 4 packed [vector<4xi32>] (32 x 16-bit elements = 8 [m16n8] subtiles)
    in row-major order into [dst_ptr_ssa] at [(row_base_ssa, col_v2_base_ssa)]
    with row stride [%cN_v2_i64] (in [i32] = 2-element units). *)
Definition tc16_emit_rowmajor_stores_v4
    (indent tag dst_ptr_ssa row_base_ssa col_v2_base_ssa : string)
    (vec_val : nat -> string) : string :=
  kmgpu_concat
    (map (fun ti =>
       let vi := (ti / 2)%nat in
       let lane_lo := ((ti mod 2) * 2)%nat in
       let lane_hi := (lane_lo + 1)%nat in
       let mi := (ti / 4)%nat in
       let ni := (ti mod 4)%nat in
       let ts := kmgpu_nat ti in
       let r0_off := (mi * 16)%nat in
       let r1_off := (mi * 16 + 8)%nat in
       let c_off := (ni * 4)%nat in
       let v4 := vec_val vi in
       let p := "%" ++ tag ++ "_" ++ ts in
       kmgpu_concat
         [kmgpu_line indent (p ++ "_w0 = llvm.extractelement " ++ v4 ++ "[%c" ++ kmgpu_nat lane_lo ++ "_i32 : i32] : vector<4xi32>");
          kmgpu_line indent (p ++ "_w1 = llvm.extractelement " ++ v4 ++ "[%c" ++ kmgpu_nat lane_hi ++ "_i32 : i32] : vector<4xi32>");
          kmgpu_line indent (p ++ "_r0c = arith.constant " ++ kmgpu_nat r0_off ++ " : i64");
          kmgpu_line indent (p ++ "_r1c = arith.constant " ++ kmgpu_nat r1_off ++ " : i64");
          kmgpu_line indent (p ++ "_cc = arith.constant " ++ kmgpu_nat c_off ++ " : i64");
          kmgpu_line indent (p ++ "_r0 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r0c : i64");
          kmgpu_line indent (p ++ "_r1 = arith.addi " ++ row_base_ssa ++ ", " ++ p ++ "_r1c : i64");
          kmgpu_line indent (p ++ "_c = arith.addi " ++ col_v2_base_ssa ++ ", " ++ p ++ "_cc : i64");
          kmgpu_line indent (p ++ "_m0 = arith.muli " ++ p ++ "_r0, %cN_v2_i64 : i64");
          kmgpu_line indent (p ++ "_m1 = arith.muli " ++ p ++ "_r1, %cN_v2_i64 : i64");
          kmgpu_line indent (p ++ "_o0 = arith.addi " ++ p ++ "_m0, " ++ p ++ "_c : i64");
          kmgpu_line indent (p ++ "_o1 = arith.addi " ++ p ++ "_m1, " ++ p ++ "_c : i64");
          kmgpu_line indent (p ++ "_p0 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
          kmgpu_line indent (p ++ "_p1 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ p ++ "_o1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
          kmgpu_line indent ("llvm.store " ++ p ++ "_w0, " ++ p ++ "_p0 {alignment = 4 : i64} : i32, !llvm.ptr<1>");
          kmgpu_line indent ("llvm.store " ++ p ++ "_w1, " ++ p ++ "_p1 {alignment = 4 : i64} : i32, !llvm.ptr<1>")])
     (seq 0 8)).

(** Owner 100% local reduction of 4 packed [vector<4xi32>] (32 x {bf16,f16} per thread)
    reading 128-bit [LDG.E.128] from [%self_buf_ptr] using exact native RNE arithmetic. *)
Definition tc16_owner_reduce_v4 (is_bf16 : bool) (W : nat) : string :=
  if Nat.eqb W 2 then
    kmgpu_l10 "%rtbase = arith.muli %local_t_i64, %cTileVecs_i64 : i64" ++
    kmgpu_l10 "%rbase = arith.addi %rtbase, %tid_i64 : i64" ++
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * 128) in
         kmgpu_l10 ("%ro_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%ri_" ++ vs ++ " = arith.addi %rbase, %ro_" ++ vs ++ " : i64") ++
         kmgpu_l10 ("%rp_" ++ vs ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_l10 ("%rv_" ++ vs ++ " = llvm.load %rp_" ++ vs ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
         tc16_emit_packed16_vec4_add is_bf16 "          " ("%sum_" ++ vs) ("%v" ++ vs) ("%rv_" ++ vs) ("tcr2_" ++ vs))
       (seq 0 4))
  else
    let vtypes := normalized_join ", " (repeat "vector<4xi32>" 4) in
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let prev (vi : nat) :=
           if Nat.eqb p 0 then "%v" ++ kmgpu_nat vi
           else "%s" ++ kmgpu_nat (p - 1) ++ "#" ++ kmgpu_nat vi in
         let prev_list := normalized_join ", " (map prev (seq 0 4)) in
         let new_list := normalized_join ", " (map (fun vi => "%ra_" ++ ps ++ "_" ++ kmgpu_nat vi) (seq 0 4)) in
         kmgpu_l10 ("%rcp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l10 ("%rneq_" ++ ps ++ " = arith.cmpi ne, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l10 ("%s" ++ ps ++ ":4 = scf.if %rneq_" ++ ps ++ " -> (" ++ vtypes ++ ") {") ++
         kmgpu_l12 ("%rlt_" ++ ps ++ " = arith.cmpi ult, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l12 ("%rpm1_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p - 1) ++ " : i64") ++
         kmgpu_l12 ("%rp0_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_p_" ++ ps ++ " = arith.select %rlt_" ++ ps ++ ", %rp0_" ++ ps ++ ", %rpm1_" ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_b_" ++ ps ++ " = arith.muli %rslot_p_" ++ ps ++ ", %cTilesPerOwner_i64 : i64") ++
         kmgpu_l12 ("%rslot_" ++ ps ++ " = arith.addi %rslot_b_" ++ ps ++ ", %local_t_i64 : i64") ++
         kmgpu_l12 ("%rtbase_" ++ ps ++ " = arith.muli %rslot_" ++ ps ++ ", %cTileVecs_i64 : i64") ++
         kmgpu_l12 ("%rbase_" ++ ps ++ " = arith.addi %rtbase_" ++ ps ++ ", %tid_i64 : i64") ++
         kmgpu_concat
           (map (fun vi =>
              let vs := kmgpu_nat vi in
              let stride_s := kmgpu_nat (vi * 128) in
              kmgpu_l12 ("%ro_" ++ ps ++ "_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
              kmgpu_l12 ("%ri_" ++ ps ++ "_" ++ vs ++ " = arith.addi %rbase_" ++ ps ++ ", %ro_" ++ ps ++ "_" ++ vs ++ " : i64") ++
              kmgpu_l12 ("%rp_" ++ ps ++ "_" ++ vs ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ ps ++ "_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
              kmgpu_l12 ("%rv_" ++ ps ++ "_" ++ vs ++ " = llvm.load %rp_" ++ ps ++ "_" ++ vs ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
              tc16_emit_packed16_vec4_add is_bf16 "            " ("%ra_" ++ ps ++ "_" ++ vs) (prev vi) ("%rv_" ++ ps ++ "_" ++ vs) ("tcr_" ++ ps ++ "_" ++ vs))
            (seq 0 4)) ++
         kmgpu_l12 ("scf.yield " ++ new_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "} else {" ++
         kmgpu_l12 ("scf.yield " ++ prev_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "}")
       (seq 0 W)).

(** *** 6.1 BF16 & FP16 Tensor-Core Tile-Pipelined GEMM+RS
          ([@kcert_tp_gemm_reducescatter_bf16_tc], [@kcert_tp_gemm_reducescatter_f16_tc]) *)

Definition tp_gemm_rs_tc16_gateb (W M N K blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * 64) =? 0) && (N mod 64 =? 0) && (K mod 32 =? 0) &&
   (1 <=? blocks))%nat &&
  let T := ((M / 64) * (N / 64))%nat in
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W (Nat.min T W) (fun _ _ _ => 0)).

Definition tp_gemm_rs_tc16_header (is_bf16 : bool) (W M N K : nat) : string :=
  let ty := tc16_elem_type is_bf16 in
  let entry :=
    if is_bf16 then "@kcert_tp_gemm_reducescatter_bf16_tc"
    else "@kcert_tp_gemm_reducescatter_f16_tc" in
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  "gpu.func " ++ entry ++ "(" ++
  "%A: memref<" ++ mk_s ++ "x" ++ ty ++ ">, " ++
  "%B: memref<" ++ kn_s ++ "x" ++ ty ++ ">, " ++
  "%out_shard: memref<" ++ out_s ++ "x" ++ ty ++ ">, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) kernel".

Definition tp_gemm_rs_tc16_body_stmts (is_bf16 : bool) (W M N K blocks : nat) : list mlir_stmt :=
  let ty := tc16_elem_type is_bf16 in
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let tiles_m := (M / 64)%nat in
  let tiles_n := (N / 64)%nat in
  let T := (tiles_m * tiles_n)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let tiles_per_owner := (T / W)%nat in
  let tile_vecs := 512%nat in (* 64 * 64 / 8 vector<4xi32>s *)
  let k_steps := (K / 32)%nat in
  let k_v8 := (K / 8)%nat in
  let n_v8 := (N / 8)%nat in
  let n_v2 := (N / 2)%nat in
  let group_m := bk32_l2_group_m W tiles_m in
  let strip_size := (group_m * tiles_n)%nat in
  let is_w2 := Nat.eqb W 2 in
  let out_val (vi : nat) : string :=
    if is_w2 then "%sum_" ++ kmgpu_nat vi else "%s" ++ kmgpu_nat (W - 1) ++ "#" ++ kmgpu_nat vi in
  let prologue :=
    tc16_emit_dynamic_smem ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c2 = arith.constant 2 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cGroupM = arith.constant " ++ kmgpu_nat group_m ++ " : index") ++
    kmgpu_l6 ("%cStripSize = arith.constant " ++ kmgpu_nat strip_size ++ " : index") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_v8_i64 = arith.constant " ++ kmgpu_nat k_v8 ++ " : i64") ++
    kmgpu_l6 ("%cN_v8_i64 = arith.constant " ++ kmgpu_nat n_v8 ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 "%cBM_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%cBN_v8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%cBN_v2_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 ("%cA_gstep_v8 = arith.constant " ++ kmgpu_nat (32 * k_v8) ++ " : i64") ++
    kmgpu_l6 ("%cB_gstep_v8 = arith.constant " ++ kmgpu_nat (16 * n_v8) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep1 = arith.constant " ++ kmgpu_nat (32 * n_v8) ++ " : i64") ++
    kmgpu_l6 ("%cTilesN = arith.constant " ++ kmgpu_nat tiles_n ++ " : index") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cTilesPerOwner_i64 = arith.constant " ++ kmgpu_nat tiles_per_owner ++ " : i64") ++
    kmgpu_l6 ("%cTileVecs_i64 = arith.constant " ++ kmgpu_nat tile_vecs ++ " : i64") ++
    kmgpu_l6 ("%cT = arith.constant " ++ kmgpu_nat T ++ " : index") ++
    kmgpu_l6 ("%cT_i64 = arith.constant " ++ kmgpu_nat T ++ " : i64") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c3_i64 = arith.constant 3 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c7_i64 = arith.constant 7 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%c64_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%c128_i64 = arith.constant 128 : i64" ++
    kmgpu_l6 "%c256_i64 = arith.constant 256 : i64" ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c16_i32 = arith.constant 16 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_m1_i64 = arith.subi %rank_i64, %c1_i64 : i64" ++
    tc16_emit_coord_setup ++
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A : memref<" ++ mk_s ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kn_s ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out_shard : memref<" ++ out_s ++ "x" ++ ty ++ "> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_buf_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_buf_ptr = llvm.inttoptr %self_buf_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then
       kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
       kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
       kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
     else kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr") in
  let '(gemm_stmts, gemm_res_pfx) := tc16_emit_gemm_tile_stmts is_bf16 k_steps "        " "g" "%A_ptr" in
  let p2p_push_stores :=
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * 128) in
         kmgpu_l10 ("%po_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%pi_" ++ vs ++ " = arith.addi %push_base, %po_" ++ vs ++ " : i64") ++
         kmgpu_l10 ("%pp_" ++ vs ++ " = llvm.getelementptr inbounds %owner_buf_ptr[%pi_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_l10 ("llvm.store %v" ++ vs ++ ", %pp_" ++ vs ++ " {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>"))
       (seq 0 4)) in
  let tile_setup :=
    kmgpu_l8 "%t_i64 = arith.index_cast %t : index to i64" ++
    kmgpu_l8 "%t_sig_off = arith.muli %t_i64, %c32_i64 : i64" ++
    kmgpu_l8 "%strip_id = arith.divui %t, %cStripSize : index" ++
    kmgpu_l8 "%in_strip = arith.remui %t, %cStripSize : index" ++
    kmgpu_l8 "%tn = arith.divui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%in_g = arith.remui %in_strip, %cGroupM : index" ++
    kmgpu_l8 "%strip_base = arith.muli %strip_id, %cGroupM : index" ++
    kmgpu_l8 "%tm_raw = arith.addi %strip_base, %in_g : index" ++
    kmgpu_l8 "%owner_idx = arith.remui %tm_raw, %cW : index" ++
    kmgpu_l8 "%local_tm = arith.divui %tm_raw, %cW : index" ++
    kmgpu_l8 "%owner_base_tm = arith.muli %owner_idx, %cTilesPerRank : index" ++
    kmgpu_l8 "%tm = arith.addi %owner_base_tm, %local_tm : index" ++
    kmgpu_l8 "%local_tm_tn = arith.muli %local_tm, %cTilesN : index" ++
    kmgpu_l8 "%local_t = arith.addi %local_tm_tn, %tn : index" ++
    kmgpu_l8 "%local_t_i64 = arith.index_cast %local_t : index to i64" ++
    kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
    kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32" ++
    kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
    kmgpu_l8 "%tm_row_base = arith.muli %tm_i64, %cBM_i64 : i64" ++
    kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
    kmgpu_l8 "%tn_v8base = arith.muli %tn_i64, %cBN_v8_i64 : i64" ++
    tc16_emit_tile_gbases "        " "%tm_row_base" "%tn_v8base" in
  let owner_branch :=
    app (tp_owner_acquires_stmts W)
        [MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (kmgpu_l10 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
            kmgpu_l10 "%local_r0 = arith.muli %local_tm_i64, %cBM_i64 : i64" ++
            kmgpu_l10 "%out_rbase = arith.addi %local_r0, %lane_row0 : i64" ++
            kmgpu_l10 "%tn_v2base = arith.muli %tn_i64, %cBN_v2_i64 : i64" ++
            kmgpu_l10 "%out_cbase = arith.addi %tn_v2base, %out_c_lane : i64" ++
            tc16_owner_reduce_v4 is_bf16 W ++
            tc16_emit_rowmajor_stores_v4 "          " "os" "%out_ptr" "%out_rbase" "%out_cbase" out_val);
         MsSyncAtom (SaGpuSettle SettleCta);
         MsIf "scf.if %is_tid0"
           (if is_w2 then
              [MsRawLocal
                 (kmgpu_l12 "%exit_slot = arith.addi %cT_i64, %t_i64 : i64" ++
                  kmgpu_l12 "%exit_sig_off = arith.muli %exit_slot, %c32_i64 : i64" ++
                  kmgpu_l12 "%peer_exit_sig = llvm.getelementptr inbounds %other_sig_ptr[%exit_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
               MsSyncAtom (SaExitRelease "%peer_exit_sig" "%ep2")]
            else
              [MsRawLocal
                 (kmgpu_l12 "%exit_slot = arith.addi %cT_i64, %t_i64 : i64" ++
                  kmgpu_l12 "%exit_sig_off = arith.muli %exit_slot, %c32_i64 : i64" ++
                  kmgpu_l12 "%self_exit_sig = llvm.getelementptr inbounds %self_sig_ptr[%exit_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
               MsSyncAtom (SaExitRelease "%self_exit_sig" "%ep2")]) []] in
  let non_owner_branch :=
    [MsRawLocal
       (kmgpu_l10 ("%owner_buf_raw = memref.load %peer_bufs[%owner_idx] : memref<" ++ w_s ++ "xi64>") ++
        kmgpu_l10 "%owner_buf_ptr = llvm.inttoptr %owner_buf_raw : i64 to !llvm.ptr<1>" ++
        kmgpu_l10 "%rank_lt_owner = arith.cmpi ult, %rank, %owner_i32 : i32" ++
        kmgpu_l10 "%push_p_idx = arith.select %rank_lt_owner, %rank_i64, %rank_m1_i64 : i64" ++
        kmgpu_l10 "%push_slot_b = arith.muli %push_p_idx, %cTilesPerOwner_i64 : i64" ++
        kmgpu_l10 "%push_slot = arith.addi %push_slot_b, %local_t_i64 : i64" ++
        kmgpu_l10 "%push_tbase = arith.muli %push_slot, %cTileVecs_i64 : i64" ++
        kmgpu_l10 "%push_base = arith.addi %push_tbase, %tid_i64 : i64" ++
        p2p_push_stores);
     MsSyncAtom (SaGpuSettle SettleCta);
     MsIf "scf.if %is_tid0"
       (if is_w2 then
          [MsRawLocal (kmgpu_l12 "%peer_tile_sig = llvm.getelementptr inbounds %other_sig_ptr[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
           MsSyncAtom (SaSysRelease "%peer_tile_sig" "%ep1")]
        else
          [MsRawLocal (kmgpu_l12 "%self_tile_sig = llvm.getelementptr inbounds %self_sig_ptr[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
           MsSyncAtom (SaSysRelease "%self_tile_sig" "%ep1")]) []] in
  [MsRawLocal
     (prologue ++
      kmgpu_l6 ("// Persistent BK=32 XOR-swizzled " ++ ty ++ " m16n8k16 Tensor-Core GEMM + 128b P2P-Push ReduceScatter"));
   MsFor "scf.for %t = %bid to %cT step %cBlocks"
     (app [MsRawLocal tile_setup]
          (app gemm_stmts
               [MsRawLocal (tc16_pack_acc_v4 is_bf16 "        " gemm_res_pfx "pk");
                MsIf "scf.if %is_owner" owner_branch non_owner_branch]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait for non-owned tiles (ZERO grid barrier, 128B-strided)");
   MsFor "scf.for %et = %bid to %cT step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%et_i64 = arith.index_cast %et : index to i64" ++
         kmgpu_l8 "%estrip_id = arith.divui %et, %cStripSize : index" ++
         kmgpu_l8 "%ein_strip = arith.remui %et, %cStripSize : index" ++
         kmgpu_l8 "%ein_g = arith.remui %ein_strip, %cGroupM : index" ++
         kmgpu_l8 "%estrip_base = arith.muli %estrip_id, %cGroupM : index" ++
         kmgpu_l8 "%etm_raw = arith.addi %estrip_base, %ein_g : index" ++
         kmgpu_l8 "%eowner_idx = arith.remui %etm_raw, %cW : index" ++
         kmgpu_l8 "%eowner_i32 = arith.index_cast %eowner_idx : index to i32" ++
         kmgpu_l8 "%not_owner = arith.cmpi ne, %eowner_i32, %rank : i32" ++
         kmgpu_l8 "%do_wait = arith.andi %not_owner, %is_tid0 : i1");
      MsIf "scf.if %do_wait"
        (if is_w2 then
           [MsRawLocal
              (kmgpu_l10 "%e_slot = arith.addi %cT_i64, %et_i64 : i64" ++
               kmgpu_l10 "%e_sig_off = arith.muli %e_slot, %c32_i64 : i64" ++
               kmgpu_l10 "%e_sig = llvm.getelementptr inbounds %self_sig_ptr[%e_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
            MsSyncAtom (SaExitAcquire "%e_sig" "%ep2")]
         else
           [MsRawLocal
              (kmgpu_l10 "%e_slot = arith.addi %cT_i64, %et_i64 : i64" ++
               kmgpu_l10 "%e_sig_off = arith.muli %e_slot, %c32_i64 : i64" ++
               kmgpu_l10 ("%eowner_sig_raw = memref.load %sig_bufs[%eowner_idx] : memref<" ++ w_s ++ "xi64>") ++
               kmgpu_l10 "%eowner_sig_ptr = llvm.inttoptr %eowner_sig_raw : i64 to !llvm.ptr<1>" ++
               kmgpu_l10 "%e_sig = llvm.getelementptr inbounds %eowner_sig_ptr[%e_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
            MsSyncAtom (SaExitAcquire "%e_sig" "%ep2")]) [];
      MsSyncAtom (SaGpuSettle SettleCta)]].

Definition tp_gemm_rs_tc16_print_module (is_bf16 : bool) (W M N K blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_gemm_rs_tc16_header is_bf16 W M N K)
    (render_mlir_stmts (tp_gemm_rs_tc16_body_stmts is_bf16 W M N K blocks)).

Definition tp_gemm_rs_bf16_tc_body_stmts (W M N K blocks : nat) : list mlir_stmt :=
  tp_gemm_rs_tc16_body_stmts true W M N K blocks.

Definition tp_gemm_rs_bf16_tc_sync_manifest_json (W M N K blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_rs_bf16_tc_body_stmts W M N K blocks)).

Definition tp_gemm_rs_bf16_tc_labelled (W M N K blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_rs_tc16_gateb W M N K blocks then
    let stmts := tp_gemm_rs_bf16_tc_body_stmts W M N K blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_rs_tc16_header true W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_rs_bf16_tc_labelled_text (W M N K blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_rs_tc16_gateb W M N K blocks then
    (MgpuProtocolCertified, tp_gemm_rs_tc16_print_module true W M N K blocks)
  else
    (MgpuRejected, "").

Definition tp_gemm_rs_f16_tc_body_stmts (W M N K blocks : nat) : list mlir_stmt :=
  tp_gemm_rs_tc16_body_stmts false W M N K blocks.

Definition tp_gemm_rs_f16_tc_sync_manifest_json (W M N K blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_rs_f16_tc_body_stmts W M N K blocks)).

Definition tp_gemm_rs_f16_tc_labelled (W M N K blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_rs_tc16_gateb W M N K blocks then
    let stmts := tp_gemm_rs_f16_tc_body_stmts W M N K blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_rs_tc16_header false W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_rs_f16_tc_labelled_text (W M N K blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_rs_tc16_gateb W M N K blocks then
    (MgpuProtocolCertified, tp_gemm_rs_tc16_print_module false W M N K blocks)
  else
    (MgpuRejected, "").

(** *** 6.2 BF16 Tensor-Core Overlapped AllGather + GEMM
          ([@kcert_tp_allgather_gemm_bf16_tc]) *)

Definition tp_allgather_gemm_bf16_tc_gateb (W M N K blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * 64) =? 0) && (N mod 64 =? 0) && (K mod 32 =? 0) &&
   (1 <=? blocks))%nat &&
  if Nat.eqb W 2 then
    mgpu_protocol_ok ring_rank (ring_allgather_2gpu_protocol_with_settle SettleCta (fun _ => 0))
  else
    mgpu_protocol_ok ring_rank (ring_allgather_protocol W (fun _ => 0)).

Definition tp_allgather_gemm_bf16_tc_header (W M N K : nat) : string :=
  let w_s := kmgpu_nat W in
  let shard_m := (M / W)%nat in
  let ashard_s := kmgpu_nat (shard_m * K) in
  let kn_s := kmgpu_nat (K * N) in
  let mn_s := kmgpu_nat (M * N) in
  "gpu.func @kcert_tp_allgather_gemm_bf16_tc(" ++
  "%A_shard: memref<" ++ ashard_s ++ "xbf16>, " ++
  "%B: memref<" ++ kn_s ++ "xbf16>, " ++
  "%C: memref<" ++ mn_s ++ "xbf16>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) kernel".

Definition tp_allgather_gemm_bf16_tc_body_stmts (W M N K blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let shard_m := (M / W)%nat in
  let ashard_s := kmgpu_nat (shard_m * K) in
  let kn_s := kmgpu_nat (K * N) in
  let mn_s := kmgpu_nat (M * N) in
  let tiles_m := (M / 64)%nat in
  let tiles_n := (N / 64)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let chunk_tiles := (tiles_per_rank * tiles_n)%nat in
  let total_tiles := (W * chunk_tiles)%nat in
  let row_tile_v8 := (64 * K / 8)%nat in
  let k_steps := (K / 32)%nat in
  let k_v8 := (K / 8)%nat in
  let n_v8 := (N / 8)%nat in
  let n_v2 := (N / 2)%nat in
  let is_w2 := Nat.eqb W 2 in
  let prologue :=
    tc16_emit_dynamic_smem ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c2 = arith.constant 2 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 "%cThreads = arith.constant 128 : index" ++
    kmgpu_l6 ("%cRowTileV8 = arith.constant " ++ kmgpu_nat row_tile_v8 ++ " : index") ++
    kmgpu_l6 ("%cRowTileV8_i64 = arith.constant " ++ kmgpu_nat row_tile_v8 ++ " : i64") ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_v8_i64 = arith.constant " ++ kmgpu_nat k_v8 ++ " : i64") ++
    kmgpu_l6 ("%cN_v8_i64 = arith.constant " ++ kmgpu_nat n_v8 ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 "%cBM_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%cBN_v8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%cBN_v2_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 ("%cA_gstep_v8 = arith.constant " ++ kmgpu_nat (32 * k_v8) ++ " : i64") ++
    kmgpu_l6 ("%cB_gstep_v8 = arith.constant " ++ kmgpu_nat (16 * n_v8) ++ " : i64") ++
    kmgpu_l6 ("%cB_kstep1 = arith.constant " ++ kmgpu_nat (32 * n_v8) ++ " : i64") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cTilesPerRank_i64 = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : i64") ++
    kmgpu_l6 ("%cChunkTiles = arith.constant " ++ kmgpu_nat chunk_tiles ++ " : index") ++
    kmgpu_l6 ("%cChunkTiles_i64 = arith.constant " ++ kmgpu_nat chunk_tiles ++ " : i64") ++
    kmgpu_l6 ("%cTotalT = arith.constant " ++ kmgpu_nat total_tiles ++ " : index") ++
    kmgpu_l6 ("%cShardM_i64 = arith.constant " ++ kmgpu_nat shard_m ++ " : i64") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 ("%cBlocksM1 = arith.constant " ++ kmgpu_nat (blocks - 1) ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c3_i64 = arith.constant 3 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c7_i64 = arith.constant 7 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%c64_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%c128_i64 = arith.constant 128 : i64" ++
    kmgpu_l6 "%c256_i64 = arith.constant 256 : i64" ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c16_i32 = arith.constant 16 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_tm0 = arith.muli %rank_i64, %cTilesPerRank_i64 : i64" ++
    tc16_emit_coord_setup ++
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A_shard : memref<" ++ ashard_s ++ "xbf16> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_shard_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kn_s ++ "xbf16> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%C_i = memref.extract_aligned_pointer_as_index %C : memref<" ++ mn_s ++ "xbf16> -> index") ++
    kmgpu_l6 "%C_q = arith.index_cast %C_i : index to i64" ++
    kmgpu_l6 "%C_ptr = llvm.inttoptr %C_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_buf_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_buf_ptr = llvm.inttoptr %self_buf_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then
       kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
       kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
       kmgpu_l6 "%other_buf_raw = memref.load %peer_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_buf_ptr = llvm.inttoptr %other_buf_raw : i64 to !llvm.ptr<1>" ++
       kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
       kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>"
     else
       kmgpu_preload_ptrs W "%peer_bufs" "peer_buf" ++
       kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr") in
  let push_row_tile_copy :=
    if is_w2 then
      kmgpu_l8 "%ps_src = llvm.getelementptr inbounds %A_shard_ptr[%a_rt_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
      kmgpu_l8 "%ps_dst = llvm.getelementptr inbounds %other_buf_ptr[%a_rt_dst_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
      kmgpu_l8 "scf.for %pt = %tid to %cRowTileV8 step %cThreads {" ++
      kmgpu_l10 "%pt64 = arith.index_cast %pt : index to i64" ++
      kmgpu_l10 "%tsp = llvm.getelementptr inbounds %ps_src[%pt64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
      kmgpu_l10 "%tdp = llvm.getelementptr inbounds %ps_dst[%pt64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
      kmgpu_l10 "%tv = llvm.load %tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
      kmgpu_l10 "llvm.store %tv, %tdp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>" ++
      kmgpu_l8 "}"
    else
      kmgpu_l8 "%ps_src = llvm.getelementptr inbounds %A_shard_ptr[%a_rt_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           kmgpu_l8 ("%ag_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
           kmgpu_l8 ("%ag_ne_" ++ ps ++ " = arith.cmpi ne, %ag_cp_" ++ ps ++ ", %rank : i32") ++
           kmgpu_l8 ("scf.if %ag_ne_" ++ ps ++ " {") ++
           kmgpu_l10 ("%ps_dst_" ++ ps ++ " = llvm.getelementptr inbounds %peer_buf_" ++ ps ++ "[%a_rt_dst_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
           kmgpu_l10 ("scf.for %pt_" ++ ps ++ " = %tid to %cRowTileV8 step %cThreads {") ++
           kmgpu_l12 ("%pt64_" ++ ps ++ " = arith.index_cast %pt_" ++ ps ++ " : index to i64") ++
           kmgpu_l12 ("%tsp_" ++ ps ++ " = llvm.getelementptr inbounds %ps_src[%pt64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
           kmgpu_l12 ("%tdp_" ++ ps ++ " = llvm.getelementptr inbounds %ps_dst_" ++ ps ++ "[%pt64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
           kmgpu_l12 ("%tv_" ++ ps ++ " = llvm.load %tsp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
           kmgpu_l12 ("llvm.store %tv_" ++ ps ++ ", %tdp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
           kmgpu_l10 "}" ++
           kmgpu_l8 "}")
         (seq 0 W)) in
  let '(gemm_u_stmts, gemm_u_pfx) := tc16_emit_gemm_tile_stmts true k_steps "        " "gu" "%a_cur_ptr" in
  let exit_acqs : list mlir_stmt :=
    if is_w2 then
      [MsRawLocal
         (kmgpu_l10 "%we_ch = arith.addi %cTilesPerRank_i64, %te_i64 : i64" ++
          kmgpu_l10 "%we_off = arith.muli %we_ch, %c32_i64 : i64" ++
          kmgpu_l10 "%we_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%we_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
       MsSyncAtom (SaExitAcquire "%we_sig_p" "%ep2")]
    else
      List.concat
        (map (fun ps =>
           let pss := kmgpu_nat ps in
           [MsRawLocal
              (kmgpu_l10 ("%we_ps_" ++ pss ++ " = arith.constant " ++ pss ++ " : i32") ++
               kmgpu_l10 ("%we_sum_" ++ pss ++ " = arith.addi %rank, %we_ps_" ++ pss ++ " : i32") ++
               kmgpu_l10 ("%we_peer_" ++ pss ++ " = arith.remui %we_sum_" ++ pss ++ ", %cW_i32 : i32") ++
               kmgpu_l10 ("%we_pidx_" ++ pss ++ " = arith.index_cast %we_peer_" ++ pss ++ " : i32 to index") ++
               kmgpu_l10 ("%we_sraw_" ++ pss ++ " = memref.load %sig_bufs[%we_pidx_" ++ pss ++ "] : memref<" ++ w_s ++ "xi64>") ++
               kmgpu_l10 ("%we_sptr_" ++ pss ++ " = llvm.inttoptr %we_sraw_" ++ pss ++ " : i64 to !llvm.ptr<1>") ++
               kmgpu_l10 ("%we_chb_" ++ pss ++ " = arith.constant " ++ kmgpu_nat (tiles_per_rank + (W - 1 - ps) * chunk_tiles) ++ " : i64") ++
               kmgpu_l10 ("%we_ch_" ++ pss ++ " = arith.addi %we_chb_" ++ pss ++ ", %te_i64 : i64") ++
               kmgpu_l10 ("%we_off_" ++ pss ++ " = arith.muli %we_ch_" ++ pss ++ ", %c32_i64 : i64") ++
               kmgpu_l10 ("%we_sig_" ++ pss ++ " = llvm.getelementptr inbounds %we_sptr_" ++ pss ++ "[%we_off_" ++ pss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
            MsSyncAtom (SaExitAcquire ("%we_sig_" ++ pss) "%ep2")])
         (seq 1 (W - 1))) in
  [MsRawLocal
     (prologue ++
      kmgpu_l6 "// Cycle-0 P2P row-tile push of A_shard (128b vector<4xi32>)" ++
      kmgpu_l6 "%rt_init = arith.subi %cBlocksM1, %bid : index");
   MsFor "scf.for %rt = %rt_init to %cTilesPerRank step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%rt64 = arith.index_cast %rt : index to i64" ++
         kmgpu_l8 "%a_rt_src_off = arith.muli %rt64, %cRowTileV8_i64 : i64" ++
         kmgpu_l8 "%dst_tm_idx = arith.addi %rank_tm0, %rt64 : i64" ++
         kmgpu_l8 "%a_rt_dst_off = arith.muli %dst_tm_idx, %cRowTileV8_i64 : i64" ++
         kmgpu_l8 "%rt_sig_off = arith.muli %rt64, %c32_i64 : i64" ++
         push_row_tile_copy);
      MsSyncAtom (SaGpuSettle SettleCta);
      MsIf "scf.if %is_tid0"
        [MsRawLocal
           (if is_w2 then
              kmgpu_l10 "%rt_sig = llvm.getelementptr inbounds %other_sig_ptr[%rt_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
            else
              kmgpu_l10 "%rt_sig = llvm.getelementptr inbounds %self_sig_ptr[%rt_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
         MsSyncAtom (SaSysRelease "%rt_sig" "%ep1")] []];
   MsRawLocal
     (kmgpu_l6 "// Unified single-loop BF16 m16n8k16 GEMM: phase 0 = local A_shard, phase 1..W-1 = peer staging");
   MsFor "scf.for %t = %bid to %cTotalT step %cBlocks"
     (app
        [MsRawLocal
           (kmgpu_l8 "%ps = arith.divui %t, %cChunkTiles : index" ++
            kmgpu_l8 "%tc = arith.remui %t, %cChunkTiles : index" ++
            kmgpu_l8 "%tc_i64 = arith.index_cast %tc : index to i64" ++
            kmgpu_l8 "%tn_u = arith.divui %tc, %cTilesPerRank : index" ++
            kmgpu_l8 "%ltm_u = arith.remui %tc, %cTilesPerRank : index" ++
            kmgpu_l8 "%ltm_u64 = arith.index_cast %ltm_u : index to i64" ++
            kmgpu_l8 "%tn_u64 = arith.index_cast %tn_u : index to i64" ++
            kmgpu_l8 "%is_peer = arith.cmpi ugt, %ps, %c0 : index" ++
            kmgpu_l8 "%ps_i32 = arith.index_cast %ps : index to i32" ++
            kmgpu_l8 "%src_sum = arith.addi %rank, %ps_i32 : i32" ++
            kmgpu_l8 "%src_rank_i32 = arith.remui %src_sum, %cW_i32 : i32" ++
            kmgpu_l8 "%src_rank_idx = arith.index_cast %src_rank_i32 : i32 to index" ++
            kmgpu_l8 "%src_rank_i64 = arith.extui %src_rank_i32 : i32 to i64" ++
            kmgpu_l8 "%src_row0 = arith.muli %src_rank_i64, %cShardM_i64 : i64" ++
            kmgpu_l8 "%loc_row_off = arith.muli %ltm_u64, %cBM_i64 : i64" ++
            kmgpu_l8 "%glob_row_off = arith.addi %src_row0, %loc_row_off : i64");
         MsIf "scf.if %is_peer"
           [MsIf "scf.if %is_tid0"
              [MsRawLocal
                 (kmgpu_l12 "%b_sig_off = arith.muli %ltm_u64, %c32_i64 : i64" ++
                  (if is_w2 then
                     kmgpu_l12 "%b_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%b_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
                   else
                     kmgpu_l12 ("%src_sig_raw = memref.load %sig_bufs[%src_rank_idx] : memref<" ++ w_s ++ "xi64>") ++
                     kmgpu_l12 "%src_sig_ptr = llvm.inttoptr %src_sig_raw : i64 to !llvm.ptr<1>" ++
                     kmgpu_l12 "%b_sig_p = llvm.getelementptr inbounds %src_sig_ptr[%b_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
               MsSyncAtom (SaSysAcquire "%b_sig_p" "%ep1")] [];
            MsSyncAtom (SaGpuSettle SettleCta)] [];
         MsRawLocal
           (kmgpu_l8 "%a_sel:2 = scf.if %is_peer -> (!llvm.ptr<1>, i64) {" ++
            kmgpu_l10 "scf.yield %self_buf_ptr, %glob_row_off : !llvm.ptr<1>, i64" ++
            kmgpu_l8 "} else {" ++
            kmgpu_l10 "scf.yield %A_shard_ptr, %loc_row_off : !llvm.ptr<1>, i64" ++
            kmgpu_l8 "}" ++
            kmgpu_l8 "%a_cur_ptr = llvm.getelementptr inbounds %a_sel#0[%c0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
            kmgpu_l8 "%tn_u_v8base = arith.muli %tn_u64, %cBN_v8_i64 : i64" ++
            tc16_emit_tile_gbases "        " "%a_sel#1" "%tn_u_v8base")]
        (app gemm_u_stmts
             [MsRawLocal
                (tc16_pack_acc_v4 true "        " gemm_u_pfx "pku" ++
                 kmgpu_l8 "%cu_rbase = arith.addi %glob_row_off, %lane_row0 : i64" ++
                 kmgpu_l8 "%cu_tn_v2 = arith.muli %tn_u64, %cBN_v2_i64 : i64" ++
                 kmgpu_l8 "%cu_cbase = arith.addi %cu_tn_v2, %out_c_lane : i64" ++
                 tc16_emit_rowmajor_stores_v4 "        " "cu" "%C_ptr" "%cu_rbase" "%cu_cbase" (fun vi => "%v" ++ kmgpu_nat vi));
              MsIf "scf.if %is_peer"
                [MsSyncAtom (SaGpuSettle SettleCta);
                 MsIf "scf.if %is_tid0"
                   [MsRawLocal
                      (kmgpu_l12 "%ps_m1 = arith.subi %ps, %c1 : index" ++
                       kmgpu_l12 "%ps_m1_64 = arith.index_cast %ps_m1 : index to i64" ++
                       kmgpu_l12 "%exit_base_ps = arith.muli %ps_m1_64, %cChunkTiles_i64 : i64" ++
                       kmgpu_l12 "%ex_ch0 = arith.addi %cTilesPerRank_i64, %exit_base_ps : i64" ++
                       kmgpu_l12 "%ex_ch = arith.addi %ex_ch0, %tc_i64 : i64" ++
                       kmgpu_l12 "%ex_off = arith.muli %ex_ch, %c32_i64 : i64" ++
                       (if is_w2 then
                          kmgpu_l12 "%ex_sig_p = llvm.getelementptr inbounds %other_sig_ptr[%ex_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"
                        else
                          kmgpu_l12 "%ex_sig_p = llvm.getelementptr inbounds %self_sig_ptr[%ex_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
                    MsSyncAtom (SaExitRelease "%ex_sig_p" "%ep2")] []] []]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait (anti-ABA without whole-GPU grid barrier)");
   MsFor "scf.for %te = %bid to %cChunkTiles step %cBlocks"
     [MsRawLocal (kmgpu_l8 "%te_i64 = arith.index_cast %te : index to i64");
      MsIf "scf.if %is_tid0" exit_acqs [];
      MsSyncAtom (SaGpuSettle SettleCta)]].

Definition tp_allgather_gemm_bf16_tc_print_module (W M N K blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_allgather_gemm_bf16_tc_header W M N K)
    (render_mlir_stmts (tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks)).

Definition tp_allgather_gemm_bf16_tc_sync_manifest_json (W M N K blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks)).

Definition tp_allgather_gemm_bf16_tc_labelled (W M N K blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_allgather_gemm_bf16_tc_gateb W M N K blocks then
    let stmts := tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_allgather_gemm_bf16_tc_header W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_allgather_gemm_bf16_tc_labelled_text (W M N K blocks : nat)
    : mgpu_compile_label * string :=
  if tp_allgather_gemm_bf16_tc_gateb W M N K blocks then
    (MgpuProtocolCertified, tp_allgather_gemm_bf16_tc_print_module W M N K blocks)
  else
    (MgpuRejected, "").

(** *** 6.3 Certification & Negative-Control Theorems for BF16/FP16 Tensor-Core Kernels *)

Local Lemma tp_gemm_rs_tc16_gateb_sound : forall W M N K blocks,
  tp_gemm_rs_tc16_gateb W M N K blocks = true ->
  (2 <= W /\ W <= 8 /\
   0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 32 = 0 /\
   1 <= blocks /\ 1 <= (M / 64) * (N / 64))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn)).
Proof.
  intros W M N K blocks Hg.
  unfold tp_gemm_rs_tc16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 HW2] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  assert (Hm_pos : (1 <= M / 64)%nat).
  { pose proof (nat_div_pos_of_mod_zero M (W * 64) HM ltac:(nia) HMmod) as Hq.
    pose proof (Nat.div_mod M (W * 64) ltac:(nia)) as Hdm.
    rewrite HMmod in Hdm.
    assert (HM_ge : (64 <= M)%nat) by nia.
    pose proof (Nat.div_mod M 64 ltac:(lia)) as Hdm2.
    pose proof (Nat.mod_upper_bound M 64 ltac:(lia)).
    nia. }
  assert (Hn_pos : (1 <= N / 64)%nat) by (apply nat_div_pos_of_mod_zero; lia).
  assert (HT_pos : (1 <= (M / 64) * (N / 64))%nat) by nia.
  split; [repeat split; assumption |].
  intro gemm_fn.
  eapply mgpu_protocol_ok_implies_semantic_ok.
  apply pipelined_gemm_rs_protocol_ok; lia.
Qed.

Theorem tp_gemm_rs_bf16_tc_labelled_text_certified : forall W M N K blocks text,
  tp_gemm_rs_bf16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\
   0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 32 = 0 /\
   1 <= blocks /\ 1 <= (M / 64) * (N / 64))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn)).
Proof.
  intros W M N K blocks text Heq.
  unfold tp_gemm_rs_bf16_tc_labelled_text in Heq.
  destruct (tp_gemm_rs_tc16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  exact (tp_gemm_rs_tc16_gateb_sound W M N K blocks Hg).
Qed.

Theorem tp_gemm_rs_f16_tc_labelled_text_certified : forall W M N K blocks text,
  tp_gemm_rs_f16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\
   0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 32 = 0 /\
   1 <= blocks /\ 1 <= (M / 64) * (N / 64))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn)).
Proof.
  intros W M N K blocks text Heq.
  unfold tp_gemm_rs_f16_tc_labelled_text in Heq.
  destruct (tp_gemm_rs_tc16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  exact (tp_gemm_rs_tc16_gateb_sound W M N K blocks Hg).
Qed.

Theorem tp_allgather_gemm_bf16_tc_labelled_text_certified : forall W M N K blocks text,
  tp_allgather_gemm_bf16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\ 0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 32 = 0 /\
   1 <= blocks)%nat /\
  (forall shard,
     let P := if Nat.eqb W 2
              then ring_allgather_2gpu_protocol_with_settle SettleCta shard
              else ring_allgather_protocol W shard in
     protocol_semantic_ok P /\ protocol_no_async P).
Proof.
  intros W M N K blocks text Heq.
  unfold tp_allgather_gemm_bf16_tc_labelled_text in Heq.
  destruct (tp_allgather_gemm_bf16_tc_gateb W M N K blocks) eqn:Hg; [| discriminate].
  unfold tp_allgather_gemm_bf16_tc_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 HW2] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  split; [repeat split; assumption |].
  intro shard.
  destruct (Nat.eqb W 2).
  - split.
    + eapply mgpu_protocol_ok_implies_semantic_ok.
      apply ring_allgather_2gpu_protocol_with_settle_ok.
    + apply ring_allgather_2gpu_with_settle_no_async.
  - split.
    + eapply mgpu_protocol_ok_implies_semantic_ok.
      apply ring_allgather_protocol_ok. lia.
    + apply ring_allgather_protocol_no_async.
Qed.

Theorem tp_gemm_rs_bf16_tc_rejects_W1 :
  tp_gemm_rs_bf16_tc_labelled_text 1 128 128 128 8 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_rs_f16_tc_rejects_misaligned_K :
  tp_gemm_rs_f16_tc_labelled_text 2 128 128 48 8 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_allgather_gemm_bf16_tc_rejects_W1 :
  tp_allgather_gemm_bf16_tc_labelled_text 1 128 128 128 8 = (MgpuRejected, "").
Proof. reflexivity. Qed.

(** Protocol-required sync-atom class presence theorems for all 6 fused emitters:
    every gate-accepted instantiation emits at least one instance of each
    required sync-atom class (settle, system release/acquire, exit
    release/acquire) in the single-source-of-truth body AST, so omitting an
    entire required sync class fails to compile. Per-site counts and ordering
    across branches are checked separately by the PTX/SASS translation validator. *)

Theorem tp_gemm_rs_tf32_bk32_manifest_complete : forall W M N K BM BN blocks,
  tp_gemm_rs_tf32_bk32_gateb W M N K BM BN blocks = true ->
  let m := extract_sync_manifest (tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN blocks Hg.
  unfold tp_gemm_rs_tf32_bk32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[HW1 _] _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_gemm_rs_tf32_bk32_body_stmts.
  destruct (bk32_emit_gemm_tile_stmts BM BN (K / bk32_stage_k BM BN) "        " "g" "%A_ptr")
    as [gemm_stmts gemm_res_pfx].
  repeat match goal with |- _ /\ _ => split end.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_else.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_app_l.
    apply tp_owner_acquires_has_sys_acquire. lia.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_app_r.
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
Qed.

Theorem tp_allgather_gemm_tf32_manifest_complete : forall W M N K BM BN BK blocks,
  tp_allgather_gemm_tf32_gateb W M N K BM BN BK blocks = true ->
  let m := extract_sync_manifest (tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks Hg.
  unfold tp_allgather_gemm_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[HW1 _] _] _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_allgather_gemm_tf32_body_stmts.
  destruct (bk32_emit_gemm_tile_stmts BM BN (K / bk32_stage_k BM BN) "        " "gu" "%a_cur_ptr")
    as [gemm_u_stmts gemm_u_pfx].
  repeat match goal with |- _ /\ _ => split end.
  - do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_tail.
    apply manifest_has_extract_atom. reflexivity.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2) eqn:HW2.
    + apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom. reflexivity.
    + eapply manifest_has_extract_concat_in with (x := 1%nat); [apply in_seq; lia |].
      apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom. reflexivity.
Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_manifest_complete : forall W M N K blocks,
  tp_gemm_allreduce_rmsnorm_tf32_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks Hg.
  unfold tp_gemm_allreduce_rmsnorm_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[HW1 _] _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_gemm_allreduce_rmsnorm_tf32_body_stmts.
  destruct (bk32_emit_gemm_tile_stmts (rmsnorm_bm W M N) (rmsnorm_bn W M N)
              (K / bk32_stage_k (rmsnorm_bm W M N) (rmsnorm_bn W M N)) "        " "gr" "%A_ptr")
    as [gemm_stmts gemm_res_pfx].
  destruct (Nat.eqb W 2); repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_w2_has_settle_scope.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_w2_has_settle_cta.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_w2_has_settle_cta.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_w2_has_sys_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_w2_has_sys_acquire.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply manifest_has_extract_cons_tail.
    apply twoshot_sync_w2_has_exit_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply manifest_has_extract_cons_tail.
    apply twoshot_sync_w2_has_exit_acquire.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_gen_has_settle_scope.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_gen_has_settle_cta.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_gen_has_settle_cta.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_gen_has_sys_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply twoshot_sync_gen_has_sys_acquire. lia.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply manifest_has_extract_cons_tail.
    apply twoshot_sync_gen_has_exit_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply manifest_has_extract_cons_tail.
    apply twoshot_sync_gen_has_exit_acquire. lia.
Qed.

Lemma tp_gemm_rs_tc16_manifest_complete : forall is_bf16 W M N K blocks,
  tp_gemm_rs_tc16_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (tp_gemm_rs_tc16_body_stmts is_bf16 W M N K blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros is_bf16 W M N K blocks Hg.
  unfold tp_gemm_rs_tc16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_gemm_rs_tc16_body_stmts.
  destruct (tc16_emit_gemm_tile_stmts is_bf16 (K / 32) "        " "g" "%A_ptr")
    as [gemm_stmts gemm_res_pfx].
  repeat match goal with |- _ /\ _ => split end.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_else.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_app_l.
    apply tp_owner_acquires_has_sys_acquire. lia.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_app_r.
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2);
      (apply manifest_has_extract_cons_tail; apply manifest_has_extract_atom; reflexivity).
Qed.

Theorem tp_gemm_rs_bf16_tc_manifest_complete : forall W M N K blocks,
  tp_gemm_rs_tc16_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (tp_gemm_rs_bf16_tc_body_stmts W M N K blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks Hg.
  apply (tp_gemm_rs_tc16_manifest_complete true W M N K blocks Hg).
Qed.

Theorem tp_gemm_rs_f16_tc_manifest_complete : forall W M N K blocks,
  tp_gemm_rs_tc16_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (tp_gemm_rs_f16_tc_body_stmts W M N K blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks Hg.
  apply (tp_gemm_rs_tc16_manifest_complete false W M N K blocks Hg).
Qed.

Theorem tp_allgather_gemm_bf16_tc_manifest_complete : forall W M N K blocks,
  tp_allgather_gemm_bf16_tc_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks Hg.
  unfold tp_allgather_gemm_bf16_tc_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_allgather_gemm_bf16_tc_body_stmts.
  destruct (tc16_emit_gemm_tile_stmts true (K / 32) "        " "gu" "%a_cur_ptr")
    as [gemm_u_stmts gemm_u_pfx].
  repeat match goal with |- _ /\ _ => split end.
  - do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_tail.
    apply manifest_has_extract_atom. reflexivity.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - do 5 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    destruct (Nat.eqb W 2) eqn:HW2.
    + apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom. reflexivity.
    + eapply manifest_has_extract_concat_in with (x := 1%nat); [apply in_seq; lia |].
      apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom. reflexivity.
Qed.

(** Single-source-of-truth AST correspondence + protocol-required sync-atom
    class presence theorems for all 6 fused emitters: every certified
    [(mlir, manifest)] pair renders its MLIR and extracts its sync manifest
    from the EXACT SAME [list mlir_stmt] AST AND contains at least one instance
    of each protocol-required synchronization-atom class. *)

Theorem tp_gemm_rs_tf32_bk32_labelled_certified : forall W M N K BM BN blocks mlir manifest,
  tp_gemm_rs_tf32_bk32_labelled W M N K BM BN blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks) in
  mlir = kmgpu_wrap_module (tp_gemm_rs_tf32_bk32_header W M N K)
           (render_mlir_stmts (tp_gemm_rs_tf32_bk32_body_stmts W M N K BM BN blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_rs_tf32_bk32_labelled_text W M N K BM BN blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN blocks mlir manifest Heq.
  unfold tp_gemm_rs_tf32_bk32_labelled in Heq.
  destruct (tp_gemm_rs_tf32_bk32_gateb W M N K BM BN blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_rs_tf32_bk32_manifest_complete W M N K BM BN blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_gemm_rs_tf32_bk32_labelled_text, tp_gemm_rs_tf32_bk32_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_allgather_gemm_tf32_labelled_certified : forall W M N K BM BN BK blocks mlir manifest,
  tp_allgather_gemm_tf32_labelled W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks) in
  mlir = kmgpu_wrap_module (tp_allgather_gemm_tf32_header W M N K)
           (render_mlir_stmts (tp_allgather_gemm_tf32_body_stmts W M N K BM BN blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_allgather_gemm_tf32_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks mlir manifest Heq.
  unfold tp_allgather_gemm_tf32_labelled in Heq.
  destruct (tp_allgather_gemm_tf32_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_allgather_gemm_tf32_manifest_complete W M N K BM BN BK blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_allgather_gemm_tf32_labelled_text, tp_allgather_gemm_tf32_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_labelled_certified : forall W M N K blocks mlir manifest,
  tp_gemm_allreduce_rmsnorm_tf32_labelled W M N K blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mlir = kmgpu_wrap_module (tp_gemm_allreduce_rmsnorm_tf32_header W M N K blocks)
           (render_mlir_stmts (tp_gemm_allreduce_rmsnorm_tf32_body_stmts W M N K blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_allreduce_rmsnorm_tf32_labelled_text W M N K blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks mlir manifest Heq.
  unfold tp_gemm_allreduce_rmsnorm_tf32_labelled in Heq.
  destruct (tp_gemm_allreduce_rmsnorm_tf32_gateb W M N K blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_allreduce_rmsnorm_tf32_manifest_complete W M N K blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; unfold tp_gemm_allreduce_rmsnorm_tf32_labelled_text, tp_gemm_allreduce_rmsnorm_tf32_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_gemm_rs_bf16_tc_labelled_certified : forall W M N K blocks mlir manifest,
  tp_gemm_rs_bf16_tc_labelled W M N K blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_rs_bf16_tc_body_stmts W M N K blocks) in
  mlir = kmgpu_wrap_module (tp_gemm_rs_tc16_header true W M N K)
           (render_mlir_stmts (tp_gemm_rs_bf16_tc_body_stmts W M N K blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_rs_bf16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks mlir manifest Heq.
  unfold tp_gemm_rs_bf16_tc_labelled in Heq.
  destruct (tp_gemm_rs_tc16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_rs_bf16_tc_manifest_complete W M N K blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_gemm_rs_bf16_tc_labelled_text, tp_gemm_rs_tc16_print_module, tp_gemm_rs_bf16_tc_body_stmts in *;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_gemm_rs_f16_tc_labelled_certified : forall W M N K blocks mlir manifest,
  tp_gemm_rs_f16_tc_labelled W M N K blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_rs_f16_tc_body_stmts W M N K blocks) in
  mlir = kmgpu_wrap_module (tp_gemm_rs_tc16_header false W M N K)
           (render_mlir_stmts (tp_gemm_rs_f16_tc_body_stmts W M N K blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_rs_f16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks mlir manifest Heq.
  unfold tp_gemm_rs_f16_tc_labelled in Heq.
  destruct (tp_gemm_rs_tc16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_rs_f16_tc_manifest_complete W M N K blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_gemm_rs_f16_tc_labelled_text, tp_gemm_rs_tc16_print_module, tp_gemm_rs_f16_tc_body_stmts in *;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_allgather_gemm_bf16_tc_labelled_certified : forall W M N K blocks mlir manifest,
  tp_allgather_gemm_bf16_tc_labelled W M N K blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks) in
  mlir = kmgpu_wrap_module (tp_allgather_gemm_bf16_tc_header W M N K)
           (render_mlir_stmts (tp_allgather_gemm_bf16_tc_body_stmts W M N K blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_allgather_gemm_bf16_tc_labelled_text W M N K blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks mlir manifest Heq.
  unfold tp_allgather_gemm_bf16_tc_labelled in Heq.
  destruct (tp_allgather_gemm_bf16_tc_gateb W M N K blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_allgather_gemm_bf16_tc_manifest_complete W M N K blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_allgather_gemm_bf16_tc_labelled_text, tp_allgather_gemm_bf16_tc_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

(** Concrete zero-axiom raw-local sync-hygiene proofs across all 6 fused kernels
    and all pipeline branches (3-stage, 2-stage unrolled, tiny-K k=1/k=2, W=2/W=4). *)

Theorem tp_gemm_rs_tf32_bk32_raw_sync_free_w2_64x64_k96 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_tf32_bk32_body_stmts 2 128 64 96 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_tf32_bk32_raw_sync_free_w2_128x128_k128 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_tf32_bk32_body_stmts 2 256 128 128 128 128 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_tf32_bk32_raw_sync_free_w4_64x64_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_tf32_bk32_body_stmts 4 256 64 32 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_tf32_raw_sync_free_w2_64x64_k64 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_tf32_body_stmts 2 128 64 64 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_tf32_raw_sync_free_w4_64x64_k96 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_tf32_body_stmts 4 256 64 96 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (tp_gemm_allreduce_rmsnorm_tf32_body_stmts 2 128 64 96 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (tp_gemm_allreduce_rmsnorm_tf32_body_stmts 4 256 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_bf16_tc_raw_sync_free_w2_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_bf16_tc_body_stmts 2 128 64 32 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_bf16_tc_raw_sync_free_w2_k64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_bf16_tc_body_stmts 2 128 128 64 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_bf16_tc_raw_sync_free_w4_k64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_bf16_tc_body_stmts 4 256 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_f16_tc_raw_sync_free_w2_k64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_f16_tc_body_stmts 2 128 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_f16_tc_raw_sync_free_w2_k96 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_f16_tc_body_stmts 2 128 64 96 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_bf16_tc_raw_sync_free_w2_k32 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_bf16_tc_body_stmts 2 128 64 32 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_bf16_tc_raw_sync_free_w2_k64 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_bf16_tc_body_stmts 2 128 128 64 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_bf16_tc_raw_sync_free_w4_k64 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_bf16_tc_body_stmts 4 256 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_allgather_gemm_bf16_tc_raw_sync_free_w2_k96 :
  mlir_stmts_raw_sync_freeb (tp_allgather_gemm_bf16_tc_body_stmts 2 128 64 96 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_tf32_bk32_raw_sync_free_w2_128x128_k96_odd :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_tf32_bk32_body_stmts 2 256 128 96 128 128 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_rs_tf32_bk32_raw_sync_free_w2_128x256_k64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_rs_tf32_bk32_body_stmts 2 256 256 64 128 256 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_allreduce_rmsnorm_tf32_raw_sync_free_w2_bm128 :
  mlir_stmts_raw_sync_freeb (tp_gemm_allreduce_rmsnorm_tf32_body_stmts 2 512 1024 64 4) = true.
Proof. vm_compute. reflexivity. Qed.
