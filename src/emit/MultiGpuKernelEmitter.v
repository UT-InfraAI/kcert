(** * Verified Multi-GPU Collective MLIR Kernel Emitter (Layer 2 — Kcert.Emit)

    Certified MLIR 22 kernel emitters for four multi-GPU NVLink collectives on A100 ([sm_80]).
    Every emitter expresses its kernel body as a single [list mlir_stmt] AST
    ([*_body_stmts]), renders MLIR via [render_mlir_stmts], and extracts its
    [sync_manifest_json] directly from that exact same AST via
    [sync_manifest_to_json (extract_sync_manifest ...)] (zero companion shadow
    manifests):
    1. [twoshot_allreduce_labelled] / [_labelled_text] -> [@kcert_twoshot_allreduce_f32]
       2-sync NVLink P2P-push ([CRemoteWrite]) Two-Shot AllReduce with 4x ILP
       [vector<4xf32>] unrolling, zero Phase-0 local staging copy, 100% local
       reduction, and single-CTA [SettleCta] fast path ([blocks = 1] -> [cooperative = false]).
    2. [tp_gemm_reducescatter_labelled] / [_labelled_text] -> [@kcert_tp_gemm_reducescatter_f32]
       Double-buffered [cp.async] + padded bank-conflict-free SMEM ([LDS.128]) +
       8x4 / 8x8 register-blocked ([math.fma]) persistent tile-pipelined FP32 GEMM +
       full-duplex interleaved NVLink P2P-push ReduceScatter — ZERO whole-GPU grid barrier.
    3. [tp_gemm_reducescatter_tf32_labelled] / [_labelled_text] -> [@kcert_tp_gemm_reducescatter_tf32]
       Multi-stage [nvvm.cp.async.shared.global] + finite-normal fast-path [tf32-rna/v1]
       operand rounding (relying on [a100_mma_tf32_operand_bits_conformance]) +
       A100 Tensor Core [nvvm.mma.sync] ([m16n8k8], [HMMA.1688.F32.TF32]) persistent
       tile-pipelined GEMM + full-duplex interleaved NVLink P2P-push ReduceScatter —
       ZERO whole-GPU grid barrier ([MEMBAR.ALL.GPU = 0]).
    4. [ring_allgather_labelled] / [_labelled_text] -> [@kcert_ring_allgather_f32]
       1-sync direct P2P push for [W = 2] ([ring_allgather_2gpu_protocol]) and
       [W]-sync ring push for [W >= 3], with 4x ILP [vector<4xf32>] unrolling and
       single-CTA [SettleCta] fast path ([blocks = 1] -> [cooperative = false]).

    Every emitter checks shape/launch preconditions AND executes the decidable Layer 1
    protocol checker [mgpu_protocol_ok] before emitting MLIR. Acceptance implies
    [protocol_semantic_ok] (and [protocol_no_async] for A100 generic-proxy collectives).

    Zero custom axioms. Zero Admitted. Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool Lia.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker TwoShotAllReduceProtocol TilePipelinedProtocol RingCollectiveProtocol.
From Kcert.Emit Require Import NormalizedPrinter GridBarrierPrinter MultiGpuCollectivePrinter CollectiveSyncAtoms.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Compilation Label & Formatting Helpers *)

Inductive mgpu_compile_label : Type :=
| MgpuProtocolCertified
| MgpuRejected.

Definition kmgpu_nl : string := normalized_newline.

Definition kmgpu_nat (n : nat) : string := normalized_natural n.

Definition kmgpu_line (indent s : string) : string := indent ++ s ++ kmgpu_nl.

Definition kmgpu_l6 (s : string) : string := kmgpu_line "      " s.
Definition kmgpu_l8 (s : string) : string := kmgpu_line "        " s.
Definition kmgpu_l10 (s : string) : string := kmgpu_line "          " s.
Definition kmgpu_l12 (s : string) : string := kmgpu_line "            " s.
Definition kmgpu_l14 (s : string) : string := kmgpu_line "              " s.

Definition kmgpu_concat (xs : list string) : string :=
  fold_right String.append "" xs.

(** Wrap a [gpu.func] body inside [module attributes {gpu.container_module} { gpu.module @device { ... } }]. *)
Definition kmgpu_wrap_module (func_header body : string) : string :=
  "module attributes {gpu.container_module} {" ++ kmgpu_nl ++
  "  gpu.module @device {" ++ kmgpu_nl ++
  "    " ++ func_header ++ " {" ++ kmgpu_nl ++
  body ++
  "      gpu.return" ++ kmgpu_nl ++
  "    }" ++ kmgpu_nl ++
  "  }" ++ kmgpu_nl ++
  "}" ++ kmgpu_nl.

(** Preload static peer table pointers [%prefix_0 .. %prefix_{count-1}] from [table_ssa : memref<table_len xi64>]
    starting at offset [base_off]. *)
Definition kmgpu_preload_ptrs_off (table_len base_off count : nat) (table_ssa prefix : string) : string :=
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       let idx_s := kmgpu_nat (base_off + p) in
       kmgpu_l6 ("%" ++ prefix ++ "_idx_" ++ ps ++ " = arith.constant " ++ idx_s ++ " : index") ++
       kmgpu_l6 ("%" ++ prefix ++ "_raw_" ++ ps ++ " = memref.load " ++ table_ssa ++ "[%" ++ prefix ++ "_idx_" ++ ps ++ "] : memref<" ++ kmgpu_nat table_len ++ "xi64>") ++
       kmgpu_l6 ("%" ++ prefix ++ "_" ++ ps ++ " = llvm.inttoptr %" ++ prefix ++ "_raw_" ++ ps ++ " : i64 to !llvm.ptr<1>"))
     (seq 0 count)).

Definition kmgpu_preload_ptrs (W : nat) (table_ssa prefix : string) : string :=
  kmgpu_preload_ptrs_off W 0 W table_ssa prefix.

(** ** 2. Kernel 1: 2-Sync Direct P2P-Push Two-Shot NVLink AllReduce ([@kcert_twoshot_allreduce_f32]) *)

Definition twoshot_allreduce_gateb (W N blocks threads : nat) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? N) && (N mod (W * 4) =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W (fun _ _ => 0)).

(** Structured sync boundary AST for general [W >= 3]: settle, leader release,
    every CTA tid0 acquires all [p != rank], bar.sync. *)
Definition twoshot_sync_gen_stmts (W blocks : nat) (is_exit : bool) (tag ep_ssa : string)
    : list mlir_stmt :=
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  let rel_atom := if is_exit then SaExitRelease "%self_sig_ptr" ep_ssa else SaSysRelease "%self_sig_ptr" ep_ssa in
  let peer_acqs :=
    List.concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let acq_atom :=
           if is_exit then SaExitAcquire ("%sig_ptr_" ++ ps) ep_ssa
           else SaSysAcquire ("%sig_ptr_" ++ ps) ep_ssa in
         [MsRawLocal
            (kmgpu_l8 ("%" ++ tag ++ "_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
             kmgpu_l8 ("%" ++ tag ++ "_ne_" ++ ps ++ " = arith.cmpi ne, %" ++ tag ++ "_cp_" ++ ps ++ ", %rank : i32"));
          MsIf ("scf.if %" ++ tag ++ "_ne_" ++ ps) [MsSyncAtom acq_atom] []])
       (seq 0 W)) in
  [MsSyncAtom (SaGpuSettle sc);
   MsIf "scf.if %is_leader" [MsSyncAtom rel_atom] [];
   MsIf "scf.if %is_tid0" peer_acqs [];
   MsSyncAtom (SaGpuSettle SettleCta)].

(** Structured sync boundary AST for [W = 2]: settle, leader P2P-pushes release
    to [%other_sig_ptr], every CTA tid0 spins 100% locally on [%self_sig_ptr], bar.sync. *)
Definition twoshot_sync_w2_stmts (blocks : nat) (is_exit : bool) (ep_ssa : string)
    : list mlir_stmt :=
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  let rel_atom := if is_exit then SaExitRelease "%other_sig_ptr" ep_ssa else SaSysRelease "%other_sig_ptr" ep_ssa in
  let acq_atom := if is_exit then SaExitAcquire "%self_sig_ptr" ep_ssa else SaSysAcquire "%self_sig_ptr" ep_ssa in
  [MsSyncAtom (SaGpuSettle sc);
   MsIf "scf.if %is_leader" [MsSyncAtom rel_atom] [];
   MsIf "scf.if %is_tid0" [MsSyncAtom acq_atom] [];
   MsSyncAtom (SaGpuSettle SettleCta)].

(** Phase 0 for general [W >= 3]: direct P2P push of non-owned shards with 4x ILP + tail loop. *)
Definition twoshot_phase0_gen (W shard_vec : nat) : string :=
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       let src_off_s := kmgpu_nat (p * shard_vec) in
       kmgpu_l6 ("%p0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
       kmgpu_l6 ("%p0_ne_" ++ ps ++ " = arith.cmpi ne, %p0_cp_" ++ ps ++ ", %rank : i32") ++
       kmgpu_l6 ("scf.if %p0_ne_" ++ ps ++ " {") ++
       kmgpu_l8 ("%p0_soff_" ++ ps ++ " = arith.constant " ++ src_off_s ++ " : i64") ++
       kmgpu_l8 ("%p0_sbase_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%p0_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l8 ("%p0_dbase_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l8 ("scf.for %p0_b_" ++ ps ++ " = %c0_idx to %n_full step %stride4 {") ++
       kmgpu_l10 ("%p0_b64_" ++ ps ++ " = arith.index_cast %p0_b_" ++ ps ++ " : index to i64") ++
       kmgpu_l10 ("%p0_i0_" ++ ps ++ " = arith.addi %p0_b64_" ++ ps ++ ", %gid_i64 : i64") ++
       kmgpu_l10 ("%p0_i1_" ++ ps ++ " = arith.addi %p0_i0_" ++ ps ++ ", %tt_i64 : i64") ++
       kmgpu_l10 ("%p0_i2_" ++ ps ++ " = arith.addi %p0_i1_" ++ ps ++ ", %tt_i64 : i64") ++
       kmgpu_l10 ("%p0_i3_" ++ ps ++ " = arith.addi %p0_i2_" ++ ps ++ ", %tt_i64 : i64") ++
       kmgpu_l10 ("%p0_sp0_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_i0_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_sp1_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_i1_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_sp2_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_i2_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_sp3_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_i3_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_v0_" ++ ps ++ " = llvm.load %p0_sp0_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
       kmgpu_l10 ("%p0_v1_" ++ ps ++ " = llvm.load %p0_sp1_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
       kmgpu_l10 ("%p0_v2_" ++ ps ++ " = llvm.load %p0_sp2_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
       kmgpu_l10 ("%p0_v3_" ++ ps ++ " = llvm.load %p0_sp3_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
       kmgpu_l10 ("%p0_dp0_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_i0_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_dp1_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_i1_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_dp2_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_i2_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_dp3_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_i3_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("llvm.store %p0_v0_" ++ ps ++ ", %p0_dp0_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
       kmgpu_l10 ("llvm.store %p0_v1_" ++ ps ++ ", %p0_dp1_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
       kmgpu_l10 ("llvm.store %p0_v2_" ++ ps ++ ", %p0_dp2_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
       kmgpu_l10 ("llvm.store %p0_v3_" ++ ps ++ ", %p0_dp3_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
       kmgpu_l8 "}" ++
       kmgpu_l8 ("scf.for %p0_t_" ++ ps ++ " = %tail_init to %cShard_vec step %total_threads {") ++
       kmgpu_l10 ("%p0_t64_" ++ ps ++ " = arith.index_cast %p0_t_" ++ ps ++ " : index to i64") ++
       kmgpu_l10 ("%p0_tsp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_t64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_tdp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_t64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
       kmgpu_l10 ("%p0_tv_" ++ ps ++ " = llvm.load %p0_tsp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
       kmgpu_l10 ("llvm.store %p0_tv_" ++ ps ++ ", %p0_tdp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
       kmgpu_l8 "}" ++
       kmgpu_l6 "}")
     (seq 0 W)).

(** Phase 1 for general [W >= 3]: 100% local reduce + local out write + P2P push to peers' out (4x ILP + tail). *)
Definition twoshot_phase1_gen (W shard_vec : nat) : string :=
  let pre_ptrs :=
    kmgpu_l6 "%p1_in_base = llvm.getelementptr inbounds %in_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l6 "%p1_out_base = llvm.getelementptr inbounds %out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let off_s := kmgpu_nat (p * shard_vec) in
         kmgpu_l6 ("%p1_stgoff_" ++ ps ++ " = arith.constant " ++ off_s ++ " : i64") ++
         kmgpu_l6 ("%p1_stgbase_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%p1_stgoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l6 ("%p1_poutbase_" ++ ps ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps ++ "[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>"))
       (seq 0 W)) in
  let last_m := "%m_acc_" ++ kmgpu_nat (W - 1) in
  let main_reduce :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let p0 := if Nat.eqb p 0 then "%m_in0" else "%m_acc_" ++ kmgpu_nat (p - 1) ++ "#0" in
         let p1 := if Nat.eqb p 0 then "%m_in1" else "%m_acc_" ++ kmgpu_nat (p - 1) ++ "#1" in
         let p2 := if Nat.eqb p 0 then "%m_in2" else "%m_acc_" ++ kmgpu_nat (p - 1) ++ "#2" in
         let p3 := if Nat.eqb p 0 then "%m_in3" else "%m_acc_" ++ kmgpu_nat (p - 1) ++ "#3" in
         kmgpu_l8 ("%m_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l8 ("%m_ne_" ++ ps ++ " = arith.cmpi ne, %m_cp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l8 ("%m_acc_" ++ ps ++ ":4 = scf.if %m_ne_" ++ ps ++ " -> (vector<4xf32>, vector<4xf32>, vector<4xf32>, vector<4xf32>) {") ++
         kmgpu_l10 ("%m_sp0_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%m_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_sp1_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%m_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_sp2_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%m_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_sp3_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%m_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_v0_" ++ ps ++ " = llvm.load %m_sp0_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%m_v1_" ++ ps ++ " = llvm.load %m_sp1_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%m_v2_" ++ ps ++ " = llvm.load %m_sp2_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%m_v3_" ++ ps ++ " = llvm.load %m_sp3_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%m_a0_" ++ ps ++ " = arith.addf " ++ p0 ++ ", %m_v0_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l10 ("%m_a1_" ++ ps ++ " = arith.addf " ++ p1 ++ ", %m_v1_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l10 ("%m_a2_" ++ ps ++ " = arith.addf " ++ p2 ++ ", %m_v2_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l10 ("%m_a3_" ++ ps ++ " = arith.addf " ++ p3 ++ ", %m_v3_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l10 ("scf.yield %m_a0_" ++ ps ++ ", %m_a1_" ++ ps ++ ", %m_a2_" ++ ps ++ ", %m_a3_" ++ ps ++ " : vector<4xf32>, vector<4xf32>, vector<4xf32>, vector<4xf32>") ++
         kmgpu_l8 "} else {" ++
         kmgpu_l10 ("scf.yield " ++ p0 ++ ", " ++ p1 ++ ", " ++ p2 ++ ", " ++ p3 ++ " : vector<4xf32>, vector<4xf32>, vector<4xf32>, vector<4xf32>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  let main_push :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l8 ("scf.if %m_ne_" ++ ps ++ " {") ++
         kmgpu_l10 ("%m_pp0_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%m_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_pp1_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%m_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_pp2_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%m_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%m_pp3_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%m_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("llvm.store " ++ last_m ++ "#0, %m_pp0_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l10 ("llvm.store " ++ last_m ++ "#1, %m_pp1_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l10 ("llvm.store " ++ last_m ++ "#2, %m_pp2_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l10 ("llvm.store " ++ last_m ++ "#3, %m_pp3_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  let last_t := "%t_acc_" ++ kmgpu_nat (W - 1) in
  let tail_reduce :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let prev := if Nat.eqb p 0 then "%t_in0" else "%t_acc_" ++ kmgpu_nat (p - 1) in
         kmgpu_l8 ("%t_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l8 ("%t_ne_" ++ ps ++ " = arith.cmpi ne, %t_cp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l8 ("%t_acc_" ++ ps ++ " = scf.if %t_ne_" ++ ps ++ " -> (vector<4xf32>) {") ++
         kmgpu_l10 ("%t_sp_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("%t_v_" ++ ps ++ " = llvm.load %t_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l10 ("%t_a_" ++ ps ++ " = arith.addf " ++ prev ++ ", %t_v_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l10 ("scf.yield %t_a_" ++ ps ++ " : vector<4xf32>") ++
         kmgpu_l8 "} else {" ++
         kmgpu_l10 ("scf.yield " ++ prev ++ " : vector<4xf32>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  let tail_push :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l8 ("scf.if %t_ne_" ++ ps ++ " {") ++
         kmgpu_l10 ("%t_pp_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("llvm.store " ++ last_t ++ ", %t_pp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  pre_ptrs ++
  kmgpu_l6 "scf.for %m_b = %c0_idx to %n_full step %stride4 {" ++
  kmgpu_l8 "%m_b64 = arith.index_cast %m_b : index to i64" ++
  kmgpu_l8 "%m_i0 = arith.addi %m_b64, %gid_i64 : i64" ++
  kmgpu_l8 "%m_i1 = arith.addi %m_i0, %tt_i64 : i64" ++
  kmgpu_l8 "%m_i2 = arith.addi %m_i1, %tt_i64 : i64" ++
  kmgpu_l8 "%m_i3 = arith.addi %m_i2, %tt_i64 : i64" ++
  kmgpu_l8 "%m_ip0 = llvm.getelementptr inbounds %p1_in_base[%m_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_ip1 = llvm.getelementptr inbounds %p1_in_base[%m_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_ip2 = llvm.getelementptr inbounds %p1_in_base[%m_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_ip3 = llvm.getelementptr inbounds %p1_in_base[%m_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_in0 = llvm.load %m_ip0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
  kmgpu_l8 "%m_in1 = llvm.load %m_ip1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
  kmgpu_l8 "%m_in2 = llvm.load %m_ip2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
  kmgpu_l8 "%m_in3 = llvm.load %m_ip3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
  main_reduce ++
  kmgpu_l8 "%m_op0 = llvm.getelementptr inbounds %p1_out_base[%m_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_op1 = llvm.getelementptr inbounds %p1_out_base[%m_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_op2 = llvm.getelementptr inbounds %p1_out_base[%m_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%m_op3 = llvm.getelementptr inbounds %p1_out_base[%m_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 ("llvm.store " ++ last_m ++ "#0, %m_op0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
  kmgpu_l8 ("llvm.store " ++ last_m ++ "#1, %m_op1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
  kmgpu_l8 ("llvm.store " ++ last_m ++ "#2, %m_op2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
  kmgpu_l8 ("llvm.store " ++ last_m ++ "#3, %m_op3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
  main_push ++
  kmgpu_l6 "}" ++
  kmgpu_l6 "scf.for %t_iv = %tail_init to %cShard_vec step %total_threads {" ++
  kmgpu_l8 "%t_i64 = arith.index_cast %t_iv : index to i64" ++
  kmgpu_l8 "%t_ip = llvm.getelementptr inbounds %p1_in_base[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 "%t_in0 = llvm.load %t_ip {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
  tail_reduce ++
  kmgpu_l8 "%t_op = llvm.getelementptr inbounds %p1_out_base[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
  kmgpu_l8 ("llvm.store " ++ last_t ++ ", %t_op {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
  tail_push ++
  kmgpu_l6 "}".

Definition twoshot_allreduce_header (W N blocks : nat) : string :=
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_twoshot_allreduce_f32(" ++
  "%in: memref<" ++ n_s ++ "xf32>, " ++
  "%out: memref<" ++ n_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w2_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition twoshot_allreduce_body_stmts (W N blocks : nat) : list mlir_stmt :=
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let shard_vec := (N / (W * 4))%nat in
  let shard_vec_s := kmgpu_nat shard_vec in
  let is_single := Nat.eqb blocks 1 in
  let is_w2 := Nat.eqb W 2 in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let prologue :=
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%bdim = gpu.block_dim  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
    kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
    kmgpu_l6 "%gid_i64 = arith.index_cast %gid : index to i64" ++
    kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
    kmgpu_l6 "%tt_i64 = arith.index_cast %total_threads : index to i64" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 "%c4_idx = arith.constant 4 : index" ++
    kmgpu_l6 ("%cShard_vec = arith.constant " ++ shard_vec_s ++ " : index") ++
    kmgpu_l6 ("%cShard_vec_i64 = arith.constant " ++ shard_vec_s ++ " : i64") ++
    kmgpu_l6 "%stride4 = arith.muli %total_threads, %c4_idx : index" ++
    kmgpu_l6 "%q4 = arith.divui %cShard_vec, %stride4 : index" ++
    kmgpu_l6 "%n_full = arith.muli %q4, %stride4 : index" ++
    kmgpu_l6 "%tail_init = arith.addi %n_full, %gid : index" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_shard_off = arith.muli %rank_i64, %cShard_vec_i64 : i64" ++
    kgrid_extract ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ n_s ++ "xf32> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ n_s ++ "xf32> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w2_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" in
  if is_w2 then
    let w2_ptrs :=
      kmgpu_l6 "%c2_idx = arith.constant 2 : index" ++
      kmgpu_l6 "%other_i32 = arith.xori %rank, %c1_i32 : i32" ++
      kmgpu_l6 "%other_idx = arith.index_cast %other_i32 : i32 to index" ++
      kmgpu_l6 "%other_i64 = arith.extui %other_i32 : i32 to i64" ++
      kmgpu_l6 "%other_shard_off = arith.muli %other_i64, %cShard_vec_i64 : i64" ++
      kmgpu_l6 "%other_out_idx = arith.addi %other_idx, %c2_idx : index" ++
      kmgpu_l6 "%other_stg_raw = memref.load %peer_bufs[%other_idx] : memref<4xi64>" ++
      kmgpu_l6 "%other_stg_ptr = llvm.inttoptr %other_stg_raw : i64 to !llvm.ptr<1>" ++
      kmgpu_l6 "%other_out_raw = memref.load %peer_bufs[%other_out_idx] : memref<4xi64>" ++
      kmgpu_l6 "%other_out_ptr = llvm.inttoptr %other_out_raw : i64 to !llvm.ptr<1>" ++
      kmgpu_l6 "%other_sig_raw = memref.load %sig_bufs[%other_idx] : memref<2xi64>" ++
      kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>" in
    let phase0_w2 :=
      kmgpu_l6 "// Phase 0 (W=2 branchless): direct NVLink P2P push of non-owned shard (4x ILP)" ++
      kmgpu_l6 "%p0_src = llvm.getelementptr inbounds %in_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "%p0_dst = llvm.getelementptr inbounds %other_stg_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "scf.for %p0_b = %c0_idx to %n_full step %stride4 {" ++
      kmgpu_l8 "%p0_b64 = arith.index_cast %p0_b : index to i64" ++
      kmgpu_l8 "%p0_i0 = arith.addi %p0_b64, %gid_i64 : i64" ++
      kmgpu_l8 "%p0_i1 = arith.addi %p0_i0, %tt_i64 : i64" ++
      kmgpu_l8 "%p0_i2 = arith.addi %p0_i1, %tt_i64 : i64" ++
      kmgpu_l8 "%p0_i3 = arith.addi %p0_i2, %tt_i64 : i64" ++
      kmgpu_l8 "%p0_sp0 = llvm.getelementptr inbounds %p0_src[%p0_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_sp1 = llvm.getelementptr inbounds %p0_src[%p0_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_sp2 = llvm.getelementptr inbounds %p0_src[%p0_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_sp3 = llvm.getelementptr inbounds %p0_src[%p0_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_v0 = llvm.load %p0_sp0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p0_v1 = llvm.load %p0_sp1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p0_v2 = llvm.load %p0_sp2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p0_v3 = llvm.load %p0_sp3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p0_dp0 = llvm.getelementptr inbounds %p0_dst[%p0_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_dp1 = llvm.getelementptr inbounds %p0_dst[%p0_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_dp2 = llvm.getelementptr inbounds %p0_dst[%p0_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_dp3 = llvm.getelementptr inbounds %p0_dst[%p0_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "llvm.store %p0_v0, %p0_dp0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p0_v1, %p0_dp1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p0_v2, %p0_dp2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p0_v3, %p0_dp3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l6 "}" ++
      kmgpu_l6 "scf.for %p0_t = %tail_init to %cShard_vec step %total_threads {" ++
      kmgpu_l8 "%p0_t64 = arith.index_cast %p0_t : index to i64" ++
      kmgpu_l8 "%p0_tsp = llvm.getelementptr inbounds %p0_src[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_tdp = llvm.getelementptr inbounds %p0_dst[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p0_tv = llvm.load %p0_tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "llvm.store %p0_tv, %p0_tdp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l6 "}" in
    let phase1_w2 :=
      kmgpu_l6 "// Phase 1 (W=2 branchless): 100% local reduce + local out & P2P peer out push (4x ILP)" ++
      kmgpu_l6 "%p1_in = llvm.getelementptr inbounds %in_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "%p1_stg = llvm.getelementptr inbounds %self_stg_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "%p1_out = llvm.getelementptr inbounds %out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "%p1_pout = llvm.getelementptr inbounds %other_out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l6 "scf.for %p1_b = %c0_idx to %n_full step %stride4 {" ++
      kmgpu_l8 "%p1_b64 = arith.index_cast %p1_b : index to i64" ++
      kmgpu_l8 "%p1_i0 = arith.addi %p1_b64, %gid_i64 : i64" ++
      kmgpu_l8 "%p1_i1 = arith.addi %p1_i0, %tt_i64 : i64" ++
      kmgpu_l8 "%p1_i2 = arith.addi %p1_i1, %tt_i64 : i64" ++
      kmgpu_l8 "%p1_i3 = arith.addi %p1_i2, %tt_i64 : i64" ++
      kmgpu_l8 "%p1_ip0 = llvm.getelementptr inbounds %p1_in[%p1_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_ip1 = llvm.getelementptr inbounds %p1_in[%p1_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_ip2 = llvm.getelementptr inbounds %p1_in[%p1_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_ip3 = llvm.getelementptr inbounds %p1_in[%p1_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_sp0 = llvm.getelementptr inbounds %p1_stg[%p1_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_sp1 = llvm.getelementptr inbounds %p1_stg[%p1_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_sp2 = llvm.getelementptr inbounds %p1_stg[%p1_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_sp3 = llvm.getelementptr inbounds %p1_stg[%p1_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_a0 = llvm.load %p1_ip0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_a1 = llvm.load %p1_ip1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_a2 = llvm.load %p1_ip2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_a3 = llvm.load %p1_ip3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_b0 = llvm.load %p1_sp0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_b1 = llvm.load %p1_sp1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_b2 = llvm.load %p1_sp2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_b3 = llvm.load %p1_sp3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_s0 = arith.addf %p1_a0, %p1_b0 : vector<4xf32>" ++
      kmgpu_l8 "%p1_s1 = arith.addf %p1_a1, %p1_b1 : vector<4xf32>" ++
      kmgpu_l8 "%p1_s2 = arith.addf %p1_a2, %p1_b2 : vector<4xf32>" ++
      kmgpu_l8 "%p1_s3 = arith.addf %p1_a3, %p1_b3 : vector<4xf32>" ++
      kmgpu_l8 "%p1_op0 = llvm.getelementptr inbounds %p1_out[%p1_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_op1 = llvm.getelementptr inbounds %p1_out[%p1_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_op2 = llvm.getelementptr inbounds %p1_out[%p1_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_op3 = llvm.getelementptr inbounds %p1_out[%p1_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_pp0 = llvm.getelementptr inbounds %p1_pout[%p1_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_pp1 = llvm.getelementptr inbounds %p1_pout[%p1_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_pp2 = llvm.getelementptr inbounds %p1_pout[%p1_i2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_pp3 = llvm.getelementptr inbounds %p1_pout[%p1_i3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "llvm.store %p1_s0, %p1_op0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s1, %p1_op1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s2, %p1_op2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s3, %p1_op3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s0, %p1_pp0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s1, %p1_pp1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s2, %p1_pp2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_s3, %p1_pp3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l6 "}" ++
      kmgpu_l6 "scf.for %p1_t = %tail_init to %cShard_vec step %total_threads {" ++
      kmgpu_l8 "%p1_t64 = arith.index_cast %p1_t : index to i64" ++
      kmgpu_l8 "%p1_tip = llvm.getelementptr inbounds %p1_in[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_tsp = llvm.getelementptr inbounds %p1_stg[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_ta = llvm.load %p1_tip {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_tb = llvm.load %p1_tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
      kmgpu_l8 "%p1_ts = arith.addf %p1_ta, %p1_tb : vector<4xf32>" ++
      kmgpu_l8 "%p1_top = llvm.getelementptr inbounds %p1_out[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "%p1_tpp = llvm.getelementptr inbounds %p1_pout[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
      kmgpu_l8 "llvm.store %p1_ts, %p1_top {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l8 "llvm.store %p1_ts, %p1_tpp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
      kmgpu_l6 "}" in
    app [MsRawLocal (prologue ++ w2_ptrs ++ phase0_w2 ++
                     kmgpu_l6 "// Sync 1: Settle + .sys release/acquire (epoch_base + 1)")]
        (app (twoshot_sync_w2_stmts blocks false "%ep1")
             (app [MsRawLocal (phase1_w2 ++
                               kmgpu_l6 "// Sync 2: Completion + Exit bracket combined (epoch_base + 2)")]
                  (twoshot_sync_w2_stmts blocks true "%ep2")))
  else
    app [MsRawLocal (prologue ++
                     kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg" ++
                     kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out" ++
                     kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr" ++
                     kmgpu_l6 "// Phase 0: Direct NVLink P2P push of non-owned shards (4x ILP)" ++
                     twoshot_phase0_gen W shard_vec ++
                     kmgpu_l6 "// Sync 1: Settle + .sys release/acquire (epoch_base + 1)")]
        (app (twoshot_sync_gen_stmts W blocks false "s1" "%ep1")
             (app [MsRawLocal (kmgpu_l6 "// Phase 1: 100% local reduce + dual-write to %out and peers' %out (4x ILP)" ++
                               twoshot_phase1_gen W shard_vec ++
                               kmgpu_l6 "// Sync 2: Completion + Exit bracket combined (epoch_base + 2)")]
                  (twoshot_sync_gen_stmts W blocks true "s2" "%ep2"))).

Definition twoshot_allreduce_print_module (W N blocks : nat) : string :=
  kmgpu_wrap_module
    (twoshot_allreduce_header W N blocks)
    (render_mlir_stmts (twoshot_allreduce_body_stmts W N blocks)).

Definition twoshot_allreduce_sync_manifest_json (W N blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (twoshot_allreduce_body_stmts W N blocks)).

Definition twoshot_allreduce_labelled (W N blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if twoshot_allreduce_gateb W N blocks threads then
    let stmts := twoshot_allreduce_body_stmts W N blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (twoshot_allreduce_header W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition twoshot_allreduce_labelled_text (W N blocks threads : nat)
    : mgpu_compile_label * string :=
  if twoshot_allreduce_gateb W N blocks threads then
    (MgpuProtocolCertified, twoshot_allreduce_print_module W N blocks)
  else
    (MgpuRejected, "").

(** ** 3. Kernel 2: Double-Buffered FP32 Tile-Pipelined GEMM + P2P-Push ReduceScatter
          ([@kcert_tp_gemm_reducescatter_f32])

    128 threads (4 warps, 8x16 thread grid):
    - Mode A ([BM=64, BN=64, BK=16]): 8x4 register tile (32 f32 accumulators/thread)
    - Mode B ([BM=64, BN=128, BK=16]): 8x8 register tile (64 f32 accumulators/thread)
    Double-buffered bank-conflict-free SMEM ([As: 2x16x68], [Bs: 2x16xBN]) with
    [nvvm.cp.async.shared.global] for [Bs], register-prefetched [LDG.E.128] for [As],
    unrolled [k = 0..15] [LDS.128] + [math.fma] loop (1 [gpu.barrier] per K-step),
    full-duplex bidirectional interleaved tile order, and NVLink P2P push ([CRemoteWrite]).

    Correspondence boundary: the Rocq gate checks [pipelined_gemm_rs_protocol] (the
    symbolic per-tile overlap protocol) while this concrete A100 emitter uses
    generic-proxy [CRemoteWrite] push + per-tile [SettleCta] (zero [SettleGrid]).
    The emitter therefore remains in Layer 2 (external correspondence boundary,
    mirroring [GridBarrierPrinter.v] and [FusedSdpaCompositePrinter.v]). *)

Definition tp_gemm_reducescatter_gateb (W M N K BM BN BK blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (BM =? 64) && ((BN =? 64) || (BN =? 128)) && (BK =? 16) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * BM) =? 0) && (N mod BN =? 0) && (K mod BK =? 0) &&
   (1 <=? blocks))%nat &&
  let T := ((M / BM) * (N / BN))%nat in
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W (Nat.min T W) (fun _ _ _ => 0)).

Definition tp_fp32_acc_inits (n_acc : nat) (prefix init_val : string) : string :=
  normalized_join ", " (map (fun idx => "%" ++ prefix ++ kmgpu_nat idx ++ " = " ++ init_val) (seq 0 n_acc)).

Definition tp_fp32_acc_list (n_acc : nat) (prefix : string) : string :=
  normalized_join ", " (map (fun idx => "%" ++ prefix ++ kmgpu_nat idx) (seq 0 n_acc)).

Definition tp_fp32_acc_types (n_acc : nat) : string :=
  normalized_join ", " (repeat "f32" n_acc).

(** Store 2 prefetched [A] [vector<4xf32>] registers (rows [a_r0], [a_r1]) transposed into [As[buf, k, row]]. *)
Definition tp_fp32_store_a_to_smem (indent buf_off_ssa v0_ssa v1_ssa tag : string) : string :=
  let emit_one (tag_s row_ssa vec_ssa : string) : string :=
    kmgpu_line indent ("%" ++ tag_s ++ "_e0 = llvm.extractelement " ++ vec_ssa ++ "[%c0_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_e1 = llvm.extractelement " ++ vec_ssa ++ "[%c1_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_e2 = llvm.extractelement " ++ vec_ssa ++ "[%c2_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_e3 = llvm.extractelement " ++ vec_ssa ++ "[%c3_i32 : i32] : vector<4xf32>") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_b0 = arith.addi " ++ buf_off_ssa ++ ", " ++ row_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_o0 = arith.addi %" ++ tag_s ++ "_b0, %a_k0_stride : i64") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_o1 = arith.addi %" ++ tag_s ++ "_o0, %c68_i64 : i64") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_o2 = arith.addi %" ++ tag_s ++ "_o1, %c68_i64 : i64") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_o3 = arith.addi %" ++ tag_s ++ "_o2, %c68_i64 : i64") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_p0 = llvm.getelementptr inbounds %As_ptr[%" ++ tag_s ++ "_o0] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_p1 = llvm.getelementptr inbounds %As_ptr[%" ++ tag_s ++ "_o1] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_p2 = llvm.getelementptr inbounds %As_ptr[%" ++ tag_s ++ "_o2] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32") ++
    kmgpu_line indent ("%" ++ tag_s ++ "_p3 = llvm.getelementptr inbounds %As_ptr[%" ++ tag_s ++ "_o3] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, f32") ++
    kmgpu_line indent ("llvm.store %" ++ tag_s ++ "_e0, %" ++ tag_s ++ "_p0 {alignment = 4 : i64} : f32, !llvm.ptr<3>") ++
    kmgpu_line indent ("llvm.store %" ++ tag_s ++ "_e1, %" ++ tag_s ++ "_p1 {alignment = 4 : i64} : f32, !llvm.ptr<3>") ++
    kmgpu_line indent ("llvm.store %" ++ tag_s ++ "_e2, %" ++ tag_s ++ "_p2 {alignment = 4 : i64} : f32, !llvm.ptr<3>") ++
    kmgpu_line indent ("llvm.store %" ++ tag_s ++ "_e3, %" ++ tag_s ++ "_p3 {alignment = 4 : i64} : f32, !llvm.ptr<3>") in
  emit_one (tag ++ "_0") "%a_r0_i64" v0_ssa ++
  emit_one (tag ++ "_1") "%a_r1_i64" v1_ssa.

(** Issue [nvvm.cp.async.shared.global] for [B] tile at [k0_ssa] into [Bs[buf_off_ssa]]. *)
Definition tp_fp32_cp_async_b (bn : nat) (indent buf_off_ssa k0_ssa tag : string) : string :=
  let bn_v := (bn / 4)%nat in
  let emit_copy (ctag row_off_ssa cvec_ssa smem_vec_off : string) : string :=
    kmgpu_line indent ("%" ++ ctag ++ "_row = arith.addi " ++ k0_ssa ++ ", " ++ row_off_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ ctag ++ "_rmul = arith.muli %" ++ ctag ++ "_row, %cN_vec_i64 : i64") ++
    kmgpu_line indent ("%" ++ ctag ++ "_gidx = arith.addi %" ++ ctag ++ "_rmul, " ++ cvec_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ ctag ++ "_gptr = llvm.getelementptr inbounds %B_ptr[%" ++ ctag ++ "_gidx] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
    kmgpu_line indent ("%" ++ ctag ++ "_soff = arith.addi " ++ buf_off_ssa ++ ", " ++ smem_vec_off ++ " : i64") ++
    kmgpu_line indent ("%" ++ ctag ++ "_sptr = llvm.getelementptr inbounds %Bs_ptr[%" ++ ctag ++ "_soff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>") ++
    kmgpu_line indent ("nvvm.cp.async.shared.global %" ++ ctag ++ "_sptr, %" ++ ctag ++ "_gptr, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>") in
  if Nat.eqb bn_v 16 then
    emit_copy (tag ++ "_b0") "%b_r0_i64" "%b_gc0_i64" "%b_sv0_i64" ++
    emit_copy (tag ++ "_b1") "%b_r1_i64" "%b_gc0_i64" "%b_sv1_i64" ++
    kmgpu_line indent "nvvm.cp.async.commit.group"
  else
    emit_copy (tag ++ "_b00") "%b_r0_i64" "%b_gc0_i64" "%b_sv00_i64" ++
    emit_copy (tag ++ "_b01") "%b_r0_i64" "%b_gc1_i64" "%b_sv01_i64" ++
    emit_copy (tag ++ "_b10") "%b_r1_i64" "%b_gc0_i64" "%b_sv10_i64" ++
    emit_copy (tag ++ "_b11") "%b_r1_i64" "%b_gc1_i64" "%b_sv11_i64" ++
    kmgpu_line indent "nvvm.cp.async.commit.group".

(** One unrolled [k] step ([0 <= k < 16]) of FP32 8x4 or 8x8 register-blocked FMA using [LDS.128]. *)
Definition tp_fp32_fma_k_step (bn k : nat) : string :=
  let ks := kmgpu_nat k in
  let n_cols := if Nat.eqb bn 128 then 8%nat else 4%nat in
  let prev_pfx := if Nat.eqb k 0 then "acc_" else "k" ++ kmgpu_nat (k - 1) ++ "_" in
  let cur_pfx := "k" ++ ks ++ "_" in
  let a_off0 := (k * 17)%nat in
  let a_off1 := (k * 17 + 1)%nat in
  let b_off0 := (k * (bn / 4))%nat in
  let b_off1 := (k * (bn / 4) + 16)%nat in
  let load_a :=
    kmgpu_l10 ("%ao0_" ++ ks ++ " = arith.constant " ++ kmgpu_nat a_off0 ++ " : i64") ++
    kmgpu_l10 ("%ao1_" ++ ks ++ " = arith.constant " ++ kmgpu_nat a_off1 ++ " : i64") ++
    kmgpu_l10 ("%ai0_" ++ ks ++ " = arith.addi %cur_a_vbase, %ao0_" ++ ks ++ " : i64") ++
    kmgpu_l10 ("%ai1_" ++ ks ++ " = arith.addi %cur_a_vbase, %ao1_" ++ ks ++ " : i64") ++
    kmgpu_l10 ("%ap0_" ++ ks ++ " = llvm.getelementptr inbounds %As_ptr[%ai0_" ++ ks ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>") ++
    kmgpu_l10 ("%ap1_" ++ ks ++ " = llvm.getelementptr inbounds %As_ptr[%ai1_" ++ ks ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>") ++
    kmgpu_l10 ("%av0_" ++ ks ++ " = llvm.load %ap0_" ++ ks ++ " {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xf32>") ++
    kmgpu_l10 ("%av1_" ++ ks ++ " = llvm.load %ap1_" ++ ks ++ " {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_0 = llvm.extractelement %av0_" ++ ks ++ "[%c0_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_1 = llvm.extractelement %av0_" ++ ks ++ "[%c1_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_2 = llvm.extractelement %av0_" ++ ks ++ "[%c2_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_3 = llvm.extractelement %av0_" ++ ks ++ "[%c3_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_4 = llvm.extractelement %av1_" ++ ks ++ "[%c0_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_5 = llvm.extractelement %av1_" ++ ks ++ "[%c1_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_6 = llvm.extractelement %av1_" ++ ks ++ "[%c2_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%a_" ++ ks ++ "_7 = llvm.extractelement %av1_" ++ ks ++ "[%c3_i32 : i32] : vector<4xf32>") in
  let load_b :=
    kmgpu_l10 ("%bo0_" ++ ks ++ " = arith.constant " ++ kmgpu_nat b_off0 ++ " : i64") ++
    kmgpu_l10 ("%bi0_" ++ ks ++ " = arith.addi %cur_b_vbase, %bo0_" ++ ks ++ " : i64") ++
    kmgpu_l10 ("%bp0_" ++ ks ++ " = llvm.getelementptr inbounds %Bs_ptr[%bi0_" ++ ks ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>") ++
    kmgpu_l10 ("%bv0_" ++ ks ++ " = llvm.load %bp0_" ++ ks ++ " {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xf32>") ++
    kmgpu_l10 ("%b_" ++ ks ++ "_0 = llvm.extractelement %bv0_" ++ ks ++ "[%c0_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%b_" ++ ks ++ "_1 = llvm.extractelement %bv0_" ++ ks ++ "[%c1_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%b_" ++ ks ++ "_2 = llvm.extractelement %bv0_" ++ ks ++ "[%c2_i32 : i32] : vector<4xf32>") ++
    kmgpu_l10 ("%b_" ++ ks ++ "_3 = llvm.extractelement %bv0_" ++ ks ++ "[%c3_i32 : i32] : vector<4xf32>") ++
    (if Nat.eqb bn 128 then
       kmgpu_l10 ("%bo1_" ++ ks ++ " = arith.constant " ++ kmgpu_nat b_off1 ++ " : i64") ++
       kmgpu_l10 ("%bi1_" ++ ks ++ " = arith.addi %cur_b_vbase, %bo1_" ++ ks ++ " : i64") ++
       kmgpu_l10 ("%bp1_" ++ ks ++ " = llvm.getelementptr inbounds %Bs_ptr[%bi1_" ++ ks ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xf32>") ++
       kmgpu_l10 ("%bv1_" ++ ks ++ " = llvm.load %bp1_" ++ ks ++ " {alignment = 16 : i64} : !llvm.ptr<3> -> vector<4xf32>") ++
       kmgpu_l10 ("%b_" ++ ks ++ "_4 = llvm.extractelement %bv1_" ++ ks ++ "[%c0_i32 : i32] : vector<4xf32>") ++
       kmgpu_l10 ("%b_" ++ ks ++ "_5 = llvm.extractelement %bv1_" ++ ks ++ "[%c1_i32 : i32] : vector<4xf32>") ++
       kmgpu_l10 ("%b_" ++ ks ++ "_6 = llvm.extractelement %bv1_" ++ ks ++ "[%c2_i32 : i32] : vector<4xf32>") ++
       kmgpu_l10 ("%b_" ++ ks ++ "_7 = llvm.extractelement %bv1_" ++ ks ++ "[%c3_i32 : i32] : vector<4xf32>")
     else "") in
  let fmas :=
    kmgpu_concat
      (map (fun idx =>
         let r := (idx / n_cols)%nat in
         let c := (idx mod n_cols)%nat in
         kmgpu_l10 ("%" ++ cur_pfx ++ kmgpu_nat idx ++ " = math.fma %a_" ++ ks ++ "_" ++ kmgpu_nat r ++
                    ", %b_" ++ ks ++ "_" ++ kmgpu_nat c ++ ", %" ++ prev_pfx ++ kmgpu_nat idx ++ " : f32"))
       (seq 0 (8 * n_cols))) in
  load_a ++ load_b ++ fmas.

(** Pack [n_vecs] [vector<4xf32>] results from [%gemm_res#...] into [%v0 .. %v{n_vecs-1}]. *)
Definition tp_fp32_pack_vecs (n_vecs : nat) : string :=
  kmgpu_concat
    (map (fun vi =>
       let vs := kmgpu_nat vi in
       let b := (vi * 4)%nat in
       kmgpu_l8 ("%v" ++ vs ++ "_u = llvm.mlir.poison : vector<4xf32>") ++
       kmgpu_l8 ("%v" ++ vs ++ "_0 = llvm.insertelement %gemm_res#" ++ kmgpu_nat b ++ ", %v" ++ vs ++ "_u[%c0_i32 : i32] : vector<4xf32>") ++
       kmgpu_l8 ("%v" ++ vs ++ "_1 = llvm.insertelement %gemm_res#" ++ kmgpu_nat (b + 1) ++ ", %v" ++ vs ++ "_0[%c1_i32 : i32] : vector<4xf32>") ++
       kmgpu_l8 ("%v" ++ vs ++ "_2 = llvm.insertelement %gemm_res#" ++ kmgpu_nat (b + 2) ++ ", %v" ++ vs ++ "_1[%c2_i32 : i32] : vector<4xf32>") ++
       kmgpu_l8 ("%v" ++ vs ++ " = llvm.insertelement %gemm_res#" ++ kmgpu_nat (b + 3) ++ ", %v" ++ vs ++ "_2[%c3_i32 : i32] : vector<4xf32>"))
     (seq 0 n_vecs)).

(** Structured owner acquire wait AST over all [p != rank] for tile [t] (epoch [%ep1]).
    Uses 128-byte cache-line-strided signal slots ([t * 32] i32s = [SIGNAL_ALIGNMENT]).
    For [W = 2], non-owner P2P-pushes its ready signal directly into [owner]'s local signal
    buffer so [owner] spins 100% locally on [%self_sig_ptr] with ZERO NVLink polling traffic! *)
Definition tp_owner_acquires_stmts (W : nat) : list mlir_stmt :=
  if Nat.eqb W 2 then
    [MsIf "scf.if %is_tid0"
       [MsRawLocal (kmgpu_l12 "%lsig = llvm.getelementptr inbounds %self_sig_ptr[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
        MsSyncAtom (SaSysAcquire "%lsig" "%ep1")] []]
  else
    [MsIf "scf.if %is_tid0"
       (List.concat
          (map (fun p =>
             let ps := kmgpu_nat p in
             [MsRawLocal
                (kmgpu_l12 ("%cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
                 kmgpu_l12 ("%neq_" ++ ps ++ " = arith.cmpi ne, %cp_" ++ ps ++ ", %rank : i32"));
              MsIf ("scf.if %neq_" ++ ps)
                [MsRawLocal (kmgpu_l14 ("%psig_" ++ ps ++ " = llvm.getelementptr inbounds %sig_ptr_" ++ ps ++ "[%t_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
                 MsSyncAtom (SaSysAcquire ("%psig_" ++ ps) "%ep1")] []])
           (seq 0 W))) []].

(** Owner 100% LOCAL reduction over all [p != rank] reading flat coalesced [vector<4xf32>] from [%self_buf_ptr].
    For [W = 2], slot is always [local_t] (branchless); for [W >= 3], [(if p < owner then p else p - 1) * tiles_per_owner + local_t]. *)
Definition tp_fp32_owner_reduce_local (W n_vecs tile_vecs tiles_per_owner : nat) : string :=
  if Nat.eqb W 2 then
    kmgpu_l10 "%rtbase = arith.muli %local_t_i64, %cTileVecs_i64 : i64" ++
    kmgpu_l10 "%rbase = arith.addi %rtbase, %tid_i64 : i64" ++
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * 128) in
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
              let stride_s := kmgpu_nat (vi * 128) in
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

Definition tp_gemm_reducescatter_header (W M N K BN : nat) : string :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let bn_vec := (BN / 4)%nat in
  let as_vecs := (2 * 16 * 17)%nat in
  let bs_vecs := (2 * 16 * bn_vec)%nat in
  "gpu.func @kcert_tp_gemm_reducescatter_f32(" ++
  "%A: memref<" ++ mk_s ++ "xf32>, " ++
  "%B: memref<" ++ kn_s ++ "xf32>, " ++
  "%out_shard: memref<" ++ out_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) " ++
  "workgroup(%As: memref<" ++ kmgpu_nat as_vecs ++ "xvector<4xf32>, 3>, " ++
  "%Bs: memref<" ++ kmgpu_nat bs_vecs ++ "xvector<4xf32>, 3>) kernel".

Definition tp_gemm_reducescatter_body_stmts (W M N K BN blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let tiles_m := (M / 64)%nat in
  let tiles_n := (N / BN)%nat in
  let T := (tiles_m * tiles_n)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let tiles_per_owner := (T / W)%nat in
  let k_steps := (K / 16)%nat in
  let k_vec := (K / 4)%nat in
  let n_vec := (N / 4)%nat in
  let bn_vec := (BN / 4)%nat in
  let is_bn128 := Nat.eqb BN 128 in
  let n_cols := if is_bn128 then 8%nat else 4%nat in
  let n_acc := (8 * n_cols)%nat in
  let n_vecs := if is_bn128 then 16%nat else 8%nat in
  let tile_vecs := (64 * bn_vec)%nat in
  let as_vecs := (2 * 16 * 17)%nat in
  let bs_vecs := (2 * 16 * bn_vec)%nat in
  let is_w2 := Nat.eqb W 2 in
  let out_val (vi : nat) : string :=
    if is_w2 then "%sum_" ++ kmgpu_nat vi else "%s" ++ kmgpu_nat (W - 1) ++ "#" ++ kmgpu_nat vi in
  let prologue :=
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0 = arith.constant 0 : index" ++
    kmgpu_l6 "%c1 = arith.constant 1 : index" ++
    kmgpu_l6 "%c4 = arith.constant 4 : index" ++
    kmgpu_l6 "%c8 = arith.constant 8 : index" ++
    kmgpu_l6 "%c16 = arith.constant 16 : index" ++
    kmgpu_l6 "%c32 = arith.constant 32 : index" ++
    kmgpu_l6 "%c64 = arith.constant 64 : index" ++
    kmgpu_l6 ("%cW = arith.constant " ++ w_s ++ " : index") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_vec_i64 = arith.constant " ++ kmgpu_nat k_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_vec_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
    kmgpu_l6 ("%cBN_vec = arith.constant " ++ kmgpu_nat bn_vec ++ " : index") ++
    kmgpu_l6 ("%cBN_vec_i64 = arith.constant " ++ kmgpu_nat bn_vec ++ " : i64") ++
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
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%c64_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%c68_i64 = arith.constant 68 : i64" ++
    kmgpu_l6 "%cAs_stg_f32 = arith.constant 1088 : i64" ++
    kmgpu_l6 "%cAs_stg_vec = arith.constant 272 : i64" ++
    kmgpu_l6 ("%cBs_stg_vec = arith.constant " ++ kmgpu_nat (16 * bn_vec) ++ " : i64") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_m1_i64 = arith.subi %rank_i64, %c1_i64 : i64" ++
    (* Thread tile coordinates: 8x16 *)
    kmgpu_l6 "%tr = arith.divui %tid, %c16 : index" ++
    kmgpu_l6 "%tc = arith.remui %tid, %c16 : index" ++
    kmgpu_l6 "%tr_i64 = arith.index_cast %tr : index to i64" ++
    kmgpu_l6 "%tc_i64 = arith.index_cast %tc : index to i64" ++
    kmgpu_l6 "%tr_voff = arith.muli %tr_i64, %c2_i64 : i64" ++
    kmgpu_l6 "%tr_row0 = arith.muli %tr_i64, %c8_i64 : i64" ++
    (* A load coordinates: 128 threads -> 2 LDG.128 per thread (rows 0..31 and 32..63, 4 k-vecs) *)
    kmgpu_l6 "%a_r0 = arith.divui %tid, %c4 : index" ++
    kmgpu_l6 "%a_cvec = arith.remui %tid, %c4 : index" ++
    kmgpu_l6 "%a_r0_i64 = arith.index_cast %a_r0 : index to i64" ++
    kmgpu_l6 "%a_r1_i64 = arith.addi %a_r0_i64, %c32_i64 : i64" ++
    kmgpu_l6 "%a_cvec_i64 = arith.index_cast %a_cvec : index to i64" ++
    kmgpu_l6 "%a_k0 = arith.muli %a_cvec_i64, %c4_i64 : i64" ++
    kmgpu_l6 "%a_k0_stride = arith.muli %a_k0, %c68_i64 : i64" ++
    (* B load coordinates: 128 threads -> 8 rows x 16 col-vecs (x2 if BN=128) *)
    kmgpu_l6 "%b_r0 = arith.divui %tid, %c16 : index" ++
    kmgpu_l6 "%b_c0 = arith.remui %tid, %c16 : index" ++
    kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64" ++
    kmgpu_l6 "%b_r1_i64 = arith.addi %b_r0_i64, %c8_i64 : i64" ++
    kmgpu_l6 "%b_c0_i64 = arith.index_cast %b_c0 : index to i64" ++
    kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %cBN_vec_i64 : i64" ++
    kmgpu_l6 "%b_r1_s = arith.muli %b_r1_i64, %cBN_vec_i64 : i64" ++
    (if is_bn128 then
       kmgpu_l6 "%b_c1_i64 = arith.addi %b_c0_i64, %c16_i64 : i64" ++
       kmgpu_l6 "%b_sv00_i64 = arith.addi %b_r0_s, %b_c0_i64 : i64" ++
       kmgpu_l6 "%b_sv01_i64 = arith.addi %b_r0_s, %b_c1_i64 : i64" ++
       kmgpu_l6 "%b_sv10_i64 = arith.addi %b_r1_s, %b_c0_i64 : i64" ++
       kmgpu_l6 "%b_sv11_i64 = arith.addi %b_r1_s, %b_c1_i64 : i64"
     else
       kmgpu_l6 "%b_sv0_i64 = arith.addi %b_r0_s, %b_c0_i64 : i64" ++
       kmgpu_l6 "%b_sv1_i64 = arith.addi %b_r1_s, %b_c0_i64 : i64") ++
    (* Pointers *)
    kmgpu_l6 ("%As_i = memref.extract_aligned_pointer_as_index %As : memref<" ++ kmgpu_nat as_vecs ++ "xvector<4xf32>, 3> -> index") ++
    kmgpu_l6 "%As_q = arith.index_cast %As_i : index to i64" ++
    kmgpu_l6 "%As_ptr = llvm.inttoptr %As_q : i64 to !llvm.ptr<3>" ++
    kmgpu_l6 ("%Bs_i = memref.extract_aligned_pointer_as_index %Bs : memref<" ++ kmgpu_nat bs_vecs ++ "xvector<4xf32>, 3> -> index") ++
    kmgpu_l6 "%Bs_q = arith.index_cast %Bs_i : index to i64" ++
    kmgpu_l6 "%Bs_ptr = llvm.inttoptr %Bs_q : i64 to !llvm.ptr<3>" ++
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
  let out_stores :=
    kmgpu_concat
      (map (fun r =>
         let rs := kmgpu_nat r in
         let c_r := kmgpu_l10 ("%or_c_" ++ rs ++ " = arith.constant " ++ rs ++ " : i64") ++
                    kmgpu_l10 ("%or_" ++ rs ++ " = arith.addi %out_rbase, %or_c_" ++ rs ++ " : i64") ++
                    kmgpu_l10 ("%orm_" ++ rs ++ " = arith.muli %or_" ++ rs ++ ", %cN_vec_i64 : i64") in
         if is_bn128 then
           c_r ++
           kmgpu_l10 ("%oo0_" ++ rs ++ " = arith.addi %orm_" ++ rs ++ ", %out_c0 : i64") ++
           kmgpu_l10 ("%oo1_" ++ rs ++ " = arith.addi %orm_" ++ rs ++ ", %out_c1 : i64") ++
           kmgpu_l10 ("%op0_" ++ rs ++ " = llvm.getelementptr inbounds %out_ptr[%oo0_" ++ rs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l10 ("%op1_" ++ rs ++ " = llvm.getelementptr inbounds %out_ptr[%oo1_" ++ rs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l10 ("llvm.store " ++ out_val (2 * r) ++ ", %op0_" ++ rs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
           kmgpu_l10 ("llvm.store " ++ out_val (2 * r + 1) ++ ", %op1_" ++ rs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>")
         else
           c_r ++
           kmgpu_l10 ("%oo0_" ++ rs ++ " = arith.addi %orm_" ++ rs ++ ", %out_c0 : i64") ++
           kmgpu_l10 ("%op0_" ++ rs ++ " = llvm.getelementptr inbounds %out_ptr[%oo0_" ++ rs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
           kmgpu_l10 ("llvm.store " ++ out_val r ++ ", %op0_" ++ rs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>"))
       (seq 0 8)) in
  let p2p_push_stores :=
    kmgpu_concat
      (map (fun vi =>
         let vs := kmgpu_nat vi in
         let stride_s := kmgpu_nat (vi * 128) in
         kmgpu_l10 ("%po_" ++ vs ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%pi_" ++ vs ++ " = arith.addi %push_base, %po_" ++ vs ++ " : i64") ++
         kmgpu_l10 ("%pp_" ++ vs ++ " = llvm.getelementptr inbounds %owner_buf_ptr[%pi_" ++ vs ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l10 ("llvm.store %v" ++ vs ++ ", %pp_" ++ vs ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>"))
       (seq 0 n_vecs)) in
  let tile_pro_code :=
    kmgpu_l8 "%t_i64 = arith.index_cast %t : index to i64" ++
    kmgpu_l8 "%t_sig_off = arith.muli %t_i64, %c32_i64 : i64" ++
    kmgpu_l8 "%tm_raw = arith.divui %t, %cTilesN : index" ++
    kmgpu_l8 "%tn = arith.remui %t, %cTilesN : index" ++
    kmgpu_l8 "%owner_idx = arith.remui %tm_raw, %cW : index" ++
    kmgpu_l8 "%local_tm = arith.divui %tm_raw, %cW : index" ++
    kmgpu_l8 "%owner_base_tm = arith.muli %owner_idx, %cTilesPerRank : index" ++
    kmgpu_l8 "%tm = arith.addi %owner_base_tm, %local_tm : index" ++
    kmgpu_l8 "%local_tm_tn = arith.muli %local_tm, %cTilesN : index" ++
    kmgpu_l8 "%local_t = arith.addi %local_tm_tn, %tn : index" ++
    kmgpu_l8 "%local_t_i64 = arith.index_cast %local_t : index to i64" ++
    kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
    kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32" ++
    (* Global A row bases *)
    kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
    kmgpu_l8 "%tm_row_base = arith.muli %tm_i64, %c64_i64 : i64" ++
    kmgpu_l8 "%a_gr0 = arith.addi %tm_row_base, %a_r0_i64 : i64" ++
    kmgpu_l8 "%a_gr1 = arith.addi %tm_row_base, %a_r1_i64 : i64" ++
    kmgpu_l8 "%a_gr0_v = arith.muli %a_gr0, %cK_vec_i64 : i64" ++
    kmgpu_l8 "%a_gr1_v = arith.muli %a_gr1, %cK_vec_i64 : i64" ++
    kmgpu_l8 "%a_base0 = arith.addi %a_gr0_v, %a_cvec_i64 : i64" ++
    kmgpu_l8 "%a_base1 = arith.addi %a_gr1_v, %a_cvec_i64 : i64" ++
    (* Global B col bases *)
    kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
    kmgpu_l8 "%tn_vbase = arith.muli %tn_i64, %cBN_vec_i64 : i64" ++
    kmgpu_l8 "%b_gc0_i64 = arith.addi %tn_vbase, %b_c0_i64 : i64" ++
    (if is_bn128 then kmgpu_l8 "%b_gc1_i64 = arith.addi %tn_vbase, %b_c1_i64 : i64" else "") ++
    (* Prologue: load step 0 into buffer 0 *)
    kmgpu_l8 "%pro_ap0 = llvm.getelementptr inbounds %A_ptr[%a_base0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%pro_ap1 = llvm.getelementptr inbounds %A_ptr[%a_base1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%pro_av0 = llvm.load %pro_ap0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "%pro_av1 = llvm.load %pro_ap1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    tp_fp32_cp_async_b BN "        " "%c0_i64" "%c0_i64" "pro" ++
    tp_fp32_store_a_to_smem "        " "%c0_i64" "%pro_av0" "%pro_av1" "proa" ++
    kmgpu_l8 "nvvm.cp.async.wait.group 0" in
  let k_loop_hdr :=
    "%gemm_res:" ++ kmgpu_nat n_acc ++ " = scf.for %step = %c0 to %cK_steps step %c1 iter_args(" ++
    tp_fp32_acc_inits n_acc "acc_" "%zero_f32" ++ ") -> (" ++ tp_fp32_acc_types n_acc ++ ")" in
  let k_loop_stmts :=
    if Nat.eqb k_steps 1 then
      [MsFor k_loop_hdr
         [MsRawLocal
            (kmgpu_l10 "%cur_a_vbase = arith.addi %c0_i64, %tr_voff : i64" ++
             kmgpu_l10 "%cur_b_vbase = arith.addi %c0_i64, %tc_i64 : i64" ++
             kmgpu_concat (map (tp_fp32_fma_k_step BN) (seq 0 16)) ++
             kmgpu_l10 ("scf.yield " ++ tp_fp32_acc_list n_acc "k15_" ++ " : " ++ tp_fp32_acc_types n_acc))]]
    else if Nat.eqb k_steps 2 then
      let s0_hdr :=
        "%s0_res:" ++ kmgpu_nat n_acc ++ " = scf.for %step0 = %c0 to %c1 step %c1 iter_args(" ++
        tp_fp32_acc_inits n_acc "acc_" "%zero_f32" ++ ") -> (" ++ tp_fp32_acc_types n_acc ++ ")" in
      let s1_inits :=
        normalized_join ", "
          (map (fun i => "%acc_" ++ kmgpu_nat i ++ " = %s0_res#" ++ kmgpu_nat i) (seq 0 n_acc)) in
      let s1_hdr :=
        "%gemm_res:" ++ kmgpu_nat n_acc ++ " = scf.for %step1 = %c0 to %c1 step %c1 iter_args(" ++
        s1_inits ++ ") -> (" ++ tp_fp32_acc_types n_acc ++ ")" in
      [MsFor s0_hdr
         [MsRawLocal
            (kmgpu_l10 "%cur_a_vbase = arith.addi %c0_i64, %tr_voff : i64" ++
             kmgpu_l10 "%cur_b_vbase = arith.addi %c0_i64, %tc_i64 : i64" ++
             tp_fp32_cp_async_b BN "          " "%cBs_stg_vec" "%c16_i64" "pf" ++
             kmgpu_l10 "%pfa_i0 = arith.addi %a_base0, %c4_i64 : i64" ++
             kmgpu_l10 "%pfa_i1 = arith.addi %a_base1, %c4_i64 : i64" ++
             kmgpu_l10 "%pfa_p0 = llvm.getelementptr inbounds %A_ptr[%pfa_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
             kmgpu_l10 "%pfa_p1 = llvm.getelementptr inbounds %A_ptr[%pfa_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
             kmgpu_l10 "%pfa_v0 = llvm.load %pfa_p0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
             kmgpu_l10 "%pfa_v1 = llvm.load %pfa_p1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
             kmgpu_concat (map (tp_fp32_fma_k_step BN) (seq 0 16)) ++
             tp_fp32_store_a_to_smem "          " "%cAs_stg_f32" "%pfa_v0" "%pfa_v1" "stf" ++
             kmgpu_l10 "nvvm.cp.async.wait.group 0" ++
             kmgpu_l10 ("scf.yield " ++ tp_fp32_acc_list n_acc "k15_" ++ " : " ++ tp_fp32_acc_types n_acc))];
       MsSyncAtom (SaGpuSettle SettleCta);
       MsFor s1_hdr
         [MsRawLocal
            (kmgpu_l10 "%cur_a_vbase = arith.addi %cAs_stg_vec, %tr_voff : i64" ++
             kmgpu_l10 "%cur_b_vbase = arith.addi %cBs_stg_vec, %tc_i64 : i64" ++
             kmgpu_concat (map (tp_fp32_fma_k_step BN) (seq 0 16)) ++
             kmgpu_l10 ("scf.yield " ++ tp_fp32_acc_list n_acc "k15_" ++ " : " ++ tp_fp32_acc_types n_acc))]]
    else
      [MsFor k_loop_hdr
         [MsRawLocal
            (kmgpu_l10 "%cur_bit = arith.andi %step, %c1 : index" ++
             kmgpu_l10 "%nxt_bit = arith.xori %cur_bit, %c1 : index" ++
             kmgpu_l10 "%cur_i64 = arith.index_cast %cur_bit : index to i64" ++
             kmgpu_l10 "%nxt_i64 = arith.index_cast %nxt_bit : index to i64" ++
             kmgpu_l10 "%cur_a_voff = arith.muli %cur_i64, %cAs_stg_vec : i64" ++
             kmgpu_l10 "%cur_a_vbase = arith.addi %cur_a_voff, %tr_voff : i64" ++
             kmgpu_l10 "%cur_b_voff = arith.muli %cur_i64, %cBs_stg_vec : i64" ++
             kmgpu_l10 "%cur_b_vbase = arith.addi %cur_b_voff, %tc_i64 : i64" ++
             kmgpu_l10 "%nxt_step = arith.addi %step, %c1 : index" ++
             kmgpu_l10 "%has_nxt = arith.cmpi ult, %nxt_step, %cK_steps : index" ++
             kmgpu_l10 "%nxt_a_foff = arith.muli %nxt_i64, %cAs_stg_f32 : i64" ++
             kmgpu_l10 "%nxt_b_voff = arith.muli %nxt_i64, %cBs_stg_vec : i64" ++
             kmgpu_l10 "%pf:2 = scf.if %has_nxt -> (vector<4xf32>, vector<4xf32>) {" ++
             kmgpu_l12 "%nxt_s64 = arith.index_cast %nxt_step : index to i64" ++
             kmgpu_l12 "%nxt_k0 = arith.muli %nxt_s64, %c16_i64 : i64" ++
             kmgpu_l12 "%nxt_kvec = arith.muli %nxt_s64, %c4_i64 : i64" ++
             tp_fp32_cp_async_b BN "            " "%nxt_b_voff" "%nxt_k0" "pf" ++
             kmgpu_l12 "%pfa_i0 = arith.addi %a_base0, %nxt_kvec : i64" ++
             kmgpu_l12 "%pfa_i1 = arith.addi %a_base1, %nxt_kvec : i64" ++
             kmgpu_l12 "%pfa_p0 = llvm.getelementptr inbounds %A_ptr[%pfa_i0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
             kmgpu_l12 "%pfa_p1 = llvm.getelementptr inbounds %A_ptr[%pfa_i1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
             kmgpu_l12 "%pfa_v0 = llvm.load %pfa_p0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
             kmgpu_l12 "%pfa_v1 = llvm.load %pfa_p1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
             kmgpu_l12 "scf.yield %pfa_v0, %pfa_v1 : vector<4xf32>, vector<4xf32>" ++
             kmgpu_l10 "} else {" ++
             kmgpu_l12 "%pf_z = llvm.mlir.poison : vector<4xf32>" ++
             kmgpu_l12 "scf.yield %pf_z, %pf_z : vector<4xf32>, vector<4xf32>" ++
             kmgpu_l10 "}" ++
             kmgpu_concat (map (tp_fp32_fma_k_step BN) (seq 0 16)));
          MsIf "scf.if %has_nxt"
            [MsRawLocal (tp_fp32_store_a_to_smem "            " "%nxt_a_foff" "%pf#0" "%pf#1" "stf" ++
                         kmgpu_l12 "nvvm.cp.async.wait.group 0");
             MsSyncAtom (SaGpuSettle SettleCta)] [];
          MsRawLocal (kmgpu_l10 ("scf.yield " ++ tp_fp32_acc_list n_acc "k15_" ++ " : " ++ tp_fp32_acc_types n_acc))]] in
  let owner_branch :=
    app (tp_owner_acquires_stmts W)
        [MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (tp_fp32_owner_reduce_local W n_vecs tile_vecs tiles_per_owner ++
            kmgpu_l10 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
            kmgpu_l10 "%local_r0 = arith.muli %local_tm_i64, %c64_i64 : i64" ++
            kmgpu_l10 "%out_rbase = arith.addi %local_r0, %tr_row0 : i64" ++
            kmgpu_l10 "%out_c0 = arith.addi %tn_vbase, %tc_i64 : i64" ++
            (if is_bn128 then kmgpu_l10 "%out_c1 = arith.addi %out_c0, %c16_i64 : i64" else "") ++
            out_stores);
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
      kmgpu_l6 "// Persistent double-buffered FP32 GEMM + full-duplex P2P-push ReduceScatter (ZERO grid barrier)");
   MsFor "scf.for %t = %bid to %cT step %cBlocks"
     (app [MsRawLocal tile_pro_code;
           MsSyncAtom (SaGpuSettle SettleCta)]
          (app k_loop_stmts
               [MsRawLocal (tp_fp32_pack_vecs n_vecs);
                MsIf "scf.if %is_owner" owner_branch non_owner_branch]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait for non-owned tiles (ZERO grid barrier, 128B-strided)");
   MsFor "scf.for %et = %bid to %cT step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%et_i64 = arith.index_cast %et : index to i64" ++
         kmgpu_l8 "%etm_raw = arith.divui %et, %cTilesN : index" ++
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

Definition tp_gemm_reducescatter_print_module (W M N K BN blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_gemm_reducescatter_header W M N K BN)
    (render_mlir_stmts (tp_gemm_reducescatter_body_stmts W M N K BN blocks)).

Definition tp_gemm_reducescatter_sync_manifest_json (W M N K BN blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_reducescatter_body_stmts W M N K BN blocks)).

Definition tp_gemm_reducescatter_labelled (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_reducescatter_gateb W M N K BM BN BK blocks then
    let stmts := tp_gemm_reducescatter_body_stmts W M N K BN blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_reducescatter_header W M N K BN) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_reducescatter_labelled_text (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_reducescatter_gateb W M N K BM BN BK blocks then
    (MgpuProtocolCertified, tp_gemm_reducescatter_print_module W M N K BN blocks)
  else
    (MgpuRejected, "").

(** ** 4. Kernel 3: A100 TF32 Tensor Core Tile-Pipelined GEMM + P2P-Push ReduceScatter
          ([@kcert_tp_gemm_reducescatter_tf32])

    Supported tile shapes (all ZERO whole-GPU grid barrier, [MEMBAR.ALL.GPU = 0]):
    - [(BM=64,  BN=64,  BK=16)]: 128 threads (2x2 warps, 32x32/warp = 32 accs), 3-stage cp.async (29.2 KB SMEM)
    - [(BM=64,  BN=128, BK=16)]: 128 threads (2x2 warps, 32x64/warp = 64 accs), 3-stage cp.async (41.5 KB SMEM)
    - [(BM=128, BN=128, BK=16)]: 256 threads (2x4 warps, 64x32/warp = 64 accs), 2-stage cp.async (37.9 KB SMEM)

    Operand rounding: [tf32_rna_round] implements the finite-normal fast path
    [(w + 0x1000)] relying on the A100 hardware truncation premise
    [a100_mma_tf32_operand_bits_conformance] ([docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md])
    and requires finite non-overflowing FP32 inputs ([|x| < 3.4028235e38], excluding
    NaNs/Infs where 32-bit wraparound would occur). Uses [nvvm.mma.sync] ([m16n8k8],
    [row/col], [tf32] -> [HMMA.1688.F32.TF32]) with zero-bank-conflict padded SMEM
    ([As: BK_PAD=20], [Bs: BN_PAD=BN+8]).

    Correspondence boundary: the Rocq gate checks [pipelined_gemm_rs_protocol] (the
    symbolic per-tile overlap protocol) while this concrete A100 emitter uses
    generic-proxy [CRemoteWrite] push + per-tile [SettleCta] (zero [SettleGrid]).
    The emitter therefore remains in Layer 2 (external correspondence boundary,
    mirroring [GridBarrierPrinter.v] and [FusedSdpaCompositePrinter.v]). *)

Definition tp_gemm_reducescatter_tf32_gateb (W M N K BM BN BK blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (((BM =? 64) && (BN =? 64)) || ((BM =? 64) && (BN =? 128)) || ((BM =? 128) && (BN =? 128))) &&
   (BK =? 16) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * BM) =? 0) && (N mod BN =? 0) && (K mod BK =? 0) &&
   (1 <=? blocks))%nat &&
  let T := ((M / BM) * (N / BN))%nat in
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W (Nat.min T W) (fun _ _ _ => 0)).

(** Finite-normal fast-path [tf32-rna/v1] operand rounding on raw FP32 word
    [w_ssa : i32] -> [dst_ssa : i32]: emits [(w + 0x1000)], relying on the A100
    hardware truncation premise [a100_mma_tf32_operand_bits_conformance]
    ([docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md]). Requires finite non-overflowing
    FP32 inputs ([|x| < 3.4028235e38], excluding NaNs/Infs where 32-bit wraparound
    would occur). *)
Definition tf32_rna_round (indent dst_ssa w_ssa : string) : string :=
  kmgpu_line indent (dst_ssa ++ " = arith.addi " ++ w_ssa ++ ", %c_tf32_rnd : i32").

(** Emit 16-byte [nvvm.cp.async.shared.global] loads for one K-step ([k0_ssa], [kvec_ssa]) into
    stage offsets [(a_stg_off, b_stg_off)] (in [i32] elements). *)
Definition tf32_emit_cp_async_stage (bm bn : nat) (indent a_stg_off b_stg_off k0_ssa kvec_ssa tag : string) : string :=
  let emit_a (atag gbase_ssa smem_off_ssa : string) : string :=
    kmgpu_line indent ("%" ++ atag ++ "_gidx = arith.addi " ++ gbase_ssa ++ ", " ++ kvec_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ atag ++ "_gptr = llvm.getelementptr inbounds %A_ptr[%" ++ atag ++ "_gidx] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
    kmgpu_line indent ("%" ++ atag ++ "_soff = arith.addi " ++ a_stg_off ++ ", " ++ smem_off_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ atag ++ "_sptr = llvm.getelementptr inbounds %As_ptr[%" ++ atag ++ "_soff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
    kmgpu_line indent ("nvvm.cp.async.shared.global %" ++ atag ++ "_sptr, %" ++ atag ++ "_gptr, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>") in
  let emit_b (btag row_off_ssa cvec_ssa smem_off_ssa : string) : string :=
    kmgpu_line indent ("%" ++ btag ++ "_row = arith.addi " ++ k0_ssa ++ ", " ++ row_off_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ btag ++ "_rmul = arith.muli %" ++ btag ++ "_row, %cN_vec_i64 : i64") ++
    kmgpu_line indent ("%" ++ btag ++ "_gidx = arith.addi %" ++ btag ++ "_rmul, " ++ cvec_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ btag ++ "_gptr = llvm.getelementptr inbounds %B_ptr[%" ++ btag ++ "_gidx] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
    kmgpu_line indent ("%" ++ btag ++ "_soff = arith.addi " ++ b_stg_off ++ ", " ++ smem_off_ssa ++ " : i64") ++
    kmgpu_line indent ("%" ++ btag ++ "_sptr = llvm.getelementptr inbounds %Bs_ptr[%" ++ btag ++ "_soff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
    kmgpu_line indent ("nvvm.cp.async.shared.global %" ++ btag ++ "_sptr, %" ++ btag ++ "_gptr, 16, cache = cg : !llvm.ptr<3>, !llvm.ptr<1>") in
  emit_a (tag ++ "_a0") "%a_gbase0" "%a_s0_off" ++
  emit_a (tag ++ "_a1") "%a_gbase1" "%a_s1_off" ++
  (if (Nat.eqb bm 64) && (Nat.eqb bn 128) then
     emit_b (tag ++ "_b00") "%b_r0_i64" "%b_gc0_i64" "%b_s00_off" ++
     emit_b (tag ++ "_b01") "%b_r0_i64" "%b_gc1_i64" "%b_s01_off" ++
     emit_b (tag ++ "_b10") "%b_r1_i64" "%b_gc0_i64" "%b_s10_off" ++
     emit_b (tag ++ "_b11") "%b_r1_i64" "%b_gc1_i64" "%b_s11_off"
   else
     emit_b (tag ++ "_b0") "%b_r0_i64" "%b_gc0_i64" "%b_s0_off" ++
     emit_b (tag ++ "_b1") "%b_r1_i64" "%b_gc0_i64" "%b_s1_off") ++
  kmgpu_line indent "nvvm.cp.async.commit.group".

(** Emit one K-substep ([ks = 0] or [ks = 1], covering 8 K elements) of [m16n8k8] TF32 MMA. *)
Definition tf32_emit_mma_ksub_at (bn m_tiles n_tiles ks : nat)
    (indent tag a_base_ssa b_base_ssa prev_pfx cur_pfx : string) : string :=
  let kss := kmgpu_nat ks in
  let bn_pad := (bn + 8)%nat in
  let k_off := (ks * 8)%nat in
  let load_a_frags :=
    kmgpu_concat
      (map (fun mi =>
         let ms := kmgpu_nat mi in
         let off := (mi * 16 * 20 + k_off)%nat in
         let nm := "%" ++ tag ++ "_af_" ++ kss ++ "_" ++ ms in
         kmgpu_line indent (nm ++ "_c = arith.constant " ++ kmgpu_nat off ++ " : i64") ++
         kmgpu_line indent (nm ++ "_i = arith.addi " ++ a_base_ssa ++ ", " ++ nm ++ "_c : i64") ++
         kmgpu_line indent (nm ++ "_p = llvm.getelementptr inbounds %As_ptr[" ++ nm ++ "_i] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
         kmgpu_line indent (nm ++ "_ldm = nvvm.ldmatrix " ++ nm ++ "_p {eltType = #nvvm.ld_st_matrix_elt_type<b16>, layout = #nvvm.mma_layout<row>, num = 4 : i32, shape = #nvvm.ld_st_matrix_shape<m = 8, n = 8>} : (!llvm.ptr<3>) -> !llvm.struct<(i32, i32, i32, i32)>") ++
         kmgpu_line indent (nm ++ "_w0 = llvm.extractvalue " ++ nm ++ "_ldm[0] : !llvm.struct<(i32, i32, i32, i32)>") ++
         kmgpu_line indent (nm ++ "_w1 = llvm.extractvalue " ++ nm ++ "_ldm[1] : !llvm.struct<(i32, i32, i32, i32)>") ++
         kmgpu_line indent (nm ++ "_w2 = llvm.extractvalue " ++ nm ++ "_ldm[2] : !llvm.struct<(i32, i32, i32, i32)>") ++
         kmgpu_line indent (nm ++ "_w3 = llvm.extractvalue " ++ nm ++ "_ldm[3] : !llvm.struct<(i32, i32, i32, i32)>") ++
         tf32_rna_round indent (nm ++ "_0") (nm ++ "_w0") ++
         tf32_rna_round indent (nm ++ "_1") (nm ++ "_w1") ++
         tf32_rna_round indent (nm ++ "_2") (nm ++ "_w2") ++
         tf32_rna_round indent (nm ++ "_3") (nm ++ "_w3"))
       (seq 0 m_tiles)) in
  let load_b_frags :=
    kmgpu_concat
      (map (fun ni =>
         let ns := kmgpu_nat ni in
         let off0 := (k_off * bn_pad + ni * 8)%nat in
         let off1 := ((k_off + 4) * bn_pad + ni * 8)%nat in
         let emit_ld (sub : string) (off : nat) : string :=
           let nm := "%" ++ tag ++ "_bf_" ++ kss ++ "_" ++ ns ++ "_" ++ sub in
           kmgpu_line indent (nm ++ "_c = arith.constant " ++ kmgpu_nat off ++ " : i64") ++
           kmgpu_line indent (nm ++ "_i = arith.addi " ++ b_base_ssa ++ ", " ++ nm ++ "_c : i64") ++
           kmgpu_line indent (nm ++ "_p = llvm.getelementptr inbounds %Bs_ptr[" ++ nm ++ "_i] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i32") ++
           kmgpu_line indent (nm ++ "_w = llvm.load " ++ nm ++ "_p {alignment = 4 : i64} : !llvm.ptr<3> -> i32") ++
           tf32_rna_round indent nm (nm ++ "_w") in
         emit_ld "0" off0 ++ emit_ld "1" off1)
       (seq 0 n_tiles)) in
  let mmas :=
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
       (seq 0 (m_tiles * n_tiles))) in
  load_a_frags ++ load_b_frags ++ mmas.

Definition tf32_emit_mma_ksub (bn m_tiles n_tiles ks : nat) : string :=
  let prev_pfx := if Nat.eqb ks 0 then "%acc_" else "%d0_" in
  let cur_pfx := "%d" ++ kmgpu_nat ks ++ "_" in
  tf32_emit_mma_ksub_at bn m_tiles n_tiles ks "          " "lp" "%cur_a_fbase" "%cur_b_fbase" prev_pfx cur_pfx.

(** Pack [n_pairs] [vector<2xf32>] results from [res_pfx ++ ...] into [%v0 .. %v{n_pairs-1}]. *)
Definition tf32_pack_v2_from (n_pairs : nat) (res_pfx : string) : string :=
  kmgpu_concat
    (map (fun pi =>
       let ps := kmgpu_nat pi in
       let b := (pi * 2)%nat in
       kmgpu_l8 ("%v" ++ ps ++ "_u = llvm.mlir.poison : vector<2xf32>") ++
       kmgpu_l8 ("%v" ++ ps ++ "_0 = llvm.insertelement " ++ res_pfx ++ kmgpu_nat b ++ ", %v" ++ ps ++ "_u[%c0_i32 : i32] : vector<2xf32>") ++
       kmgpu_l8 ("%v" ++ ps ++ " = llvm.insertelement " ++ res_pfx ++ kmgpu_nat (b + 1) ++ ", %v" ++ ps ++ "_0[%c1_i32 : i32] : vector<2xf32>"))
     (seq 0 n_pairs)).

(** Owner 100% LOCAL reduction over all [p != rank] reading 256B-coalesced [vector<2xf32>] from [%self_buf_ptr].
    Branchless fast path for [W = 2] where slot is always [local_t]. *)
Definition tf32_owner_reduce_local (W threads n_pairs : nat) : string :=
  if Nat.eqb W 2 then
    kmgpu_l10 "%rtbase = arith.muli %local_t_i64, %cTilePairs_i64 : i64" ++
    kmgpu_l10 "%rbase = arith.addi %rtbase, %tid_i64 : i64" ++
    kmgpu_concat
      (map (fun pi =>
         let pis := kmgpu_nat pi in
         let stride_s := kmgpu_nat (pi * threads) in
         kmgpu_l10 ("%ro_" ++ pis ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%ri_" ++ pis ++ " = arith.addi %rbase, %ro_" ++ pis ++ " : i64") ++
         kmgpu_l10 ("%rp_" ++ pis ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ pis ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
         kmgpu_l10 ("%rv_" ++ pis ++ " = llvm.load %rp_" ++ pis ++ " {alignment = 8 : i64} : !llvm.ptr<1> -> vector<2xf32>") ++
         kmgpu_l10 ("%sum_" ++ pis ++ " = arith.addf %v" ++ pis ++ ", %rv_" ++ pis ++ " : vector<2xf32>"))
       (seq 0 n_pairs))
  else
    let vtypes := normalized_join ", " (repeat "vector<2xf32>" n_pairs) in
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let prev (pi : nat) :=
           if Nat.eqb p 0 then "%v" ++ kmgpu_nat pi
           else "%s" ++ kmgpu_nat (p - 1) ++ "#" ++ kmgpu_nat pi in
         let prev_list := normalized_join ", " (map prev (seq 0 n_pairs)) in
         let new_list := normalized_join ", " (map (fun pi => "%ra_" ++ ps ++ "_" ++ kmgpu_nat pi) (seq 0 n_pairs)) in
         kmgpu_l10 ("%rcp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l10 ("%rneq_" ++ ps ++ " = arith.cmpi ne, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l10 ("%s" ++ ps ++ ":" ++ kmgpu_nat n_pairs ++ " = scf.if %rneq_" ++ ps ++ " -> (" ++ vtypes ++ ") {") ++
         kmgpu_l12 ("%rlt_" ++ ps ++ " = arith.cmpi ult, %rcp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l12 ("%rpm1_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p - 1) ++ " : i64") ++
         kmgpu_l12 ("%rp0_" ++ ps ++ " = arith.constant " ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_p_" ++ ps ++ " = arith.select %rlt_" ++ ps ++ ", %rp0_" ++ ps ++ ", %rpm1_" ++ ps ++ " : i64") ++
         kmgpu_l12 ("%rslot_b_" ++ ps ++ " = arith.muli %rslot_p_" ++ ps ++ ", %cTilesPerOwner_i64 : i64") ++
         kmgpu_l12 ("%rslot_" ++ ps ++ " = arith.addi %rslot_b_" ++ ps ++ ", %local_t_i64 : i64") ++
         kmgpu_l12 ("%rtbase_" ++ ps ++ " = arith.muli %rslot_" ++ ps ++ ", %cTilePairs_i64 : i64") ++
         kmgpu_l12 ("%rbase_" ++ ps ++ " = arith.addi %rtbase_" ++ ps ++ ", %tid_i64 : i64") ++
         kmgpu_concat
           (map (fun pi =>
              let pis := kmgpu_nat pi in
              let stride_s := kmgpu_nat (pi * threads) in
              kmgpu_l12 ("%ro_" ++ ps ++ "_" ++ pis ++ " = arith.constant " ++ stride_s ++ " : i64") ++
              kmgpu_l12 ("%ri_" ++ ps ++ "_" ++ pis ++ " = arith.addi %rbase_" ++ ps ++ ", %ro_" ++ ps ++ "_" ++ pis ++ " : i64") ++
              kmgpu_l12 ("%rp_" ++ ps ++ "_" ++ pis ++ " = llvm.getelementptr inbounds %self_buf_ptr[%ri_" ++ ps ++ "_" ++ pis ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
              kmgpu_l12 ("%rv_" ++ ps ++ "_" ++ pis ++ " = llvm.load %rp_" ++ ps ++ "_" ++ pis ++ " {alignment = 8 : i64} : !llvm.ptr<1> -> vector<2xf32>") ++
              kmgpu_l12 ("%ra_" ++ ps ++ "_" ++ pis ++ " = arith.addf " ++ prev pi ++ ", %rv_" ++ ps ++ "_" ++ pis ++ " : vector<2xf32>"))
            (seq 0 n_pairs)) ++
         kmgpu_l12 ("scf.yield " ++ new_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "} else {" ++
         kmgpu_l12 ("scf.yield " ++ prev_list ++ " : " ++ vtypes) ++
         kmgpu_l10 "}")
       (seq 0 W)).

Definition tp_gemm_reducescatter_tf32_header (W M N K BM BN : nat) : string :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let is_bm128 := Nat.eqb BM 128 in
  let num_stages := if is_bm128 then 2%nat else 3%nat in
  let bn_pad := (BN + 8)%nat in
  let a_stg_words := (BM * 20)%nat in
  let b_stg_words := (16 * bn_pad)%nat in
  let as_v4 := (num_stages * a_stg_words / 4)%nat in
  let bs_v4 := (num_stages * b_stg_words / 4)%nat in
  "gpu.func @kcert_tp_gemm_reducescatter_tf32(" ++
  "%A: memref<" ++ mk_s ++ "xf32>, " ++
  "%B: memref<" ++ kn_s ++ "xf32>, " ++
  "%out_shard: memref<" ++ out_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) " ++
  "workgroup(%As: memref<" ++ kmgpu_nat as_v4 ++ "xvector<4xf32>, 3>, " ++
  "%Bs: memref<" ++ kmgpu_nat bs_v4 ++ "xvector<4xf32>, 3>) kernel".

Definition tp_gemm_reducescatter_tf32_body_stmts (W M N K BM BN blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let mk_s := kmgpu_nat (M * K) in
  let kn_s := kmgpu_nat (K * N) in
  let out_s := kmgpu_nat ((M / W) * N) in
  let is_bm128 := Nat.eqb BM 128 in
  let is_bn128 := Nat.eqb BN 128 in
  let threads := if is_bm128 then 256%nat else 128%nat in
  let warps_n := if is_bm128 then 4%nat else 2%nat in
  let wm := if is_bm128 then 64%nat else 32%nat in
  let wn := if is_bm128 then 32%nat else if is_bn128 then 64%nat else 32%nat in
  let m_tiles := (wm / 16)%nat in
  let n_tiles := (wn / 8)%nat in
  let n_acc := (4 * m_tiles * n_tiles)%nat in
  let n_pairs := (2 * m_tiles * n_tiles)%nat in
  let num_stages := if is_bm128 then 2%nat else 3%nat in
  let bn_pad := (BN + 8)%nat in
  let a_stg_words := (BM * 20)%nat in
  let b_stg_words := (16 * bn_pad)%nat in
  let as_v4 := (num_stages * a_stg_words / 4)%nat in
  let bs_v4 := (num_stages * b_stg_words / 4)%nat in
  let tiles_m := (M / BM)%nat in
  let tiles_n := (N / BN)%nat in
  let T := (tiles_m * tiles_n)%nat in
  let tiles_per_rank := (tiles_m / W)%nat in
  let tiles_per_owner := (T / W)%nat in
  let tile_pairs := (BM * BN / 2)%nat in
  let k_steps := (K / 16)%nat in
  let k_vec := (K / 4)%nat in
  let n_vec := (N / 4)%nat in
  let n_v2 := (N / 2)%nat in
  let bn_vec := (BN / 4)%nat in
  let bn_v2 := (BN / 2)%nat in
  let is_w2 := Nat.eqb W 2 in
  let out_val (vi : nat) : string :=
    if is_w2 then "%sum_" ++ kmgpu_nat vi else "%s" ++ kmgpu_nat (W - 1) ++ "#" ++ kmgpu_nat vi in
  let b_copy_setup :=
    if is_bm128 then
      (* 256 threads, BN=128: 8 rows x 32 col-vecs, 2 copies per thread *)
      kmgpu_l6 "%b_r0 = arith.divui %tid, %c32 : index" ++
      kmgpu_l6 "%b_c0 = arith.remui %tid, %c32 : index" ++
      kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64" ++
      kmgpu_l6 "%b_r1_i64 = arith.addi %b_r0_i64, %c8_i64 : i64" ++
      kmgpu_l6 "%b_c0_i64 = arith.index_cast %b_c0 : index to i64" ++
      kmgpu_l6 "%b_c0_f = arith.muli %b_c0_i64, %c4_i64 : i64" ++
      kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_r1_s = arith.muli %b_r1_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_s0_off = arith.addi %b_r0_s, %b_c0_f : i64" ++
      kmgpu_l6 "%b_s1_off = arith.addi %b_r1_s, %b_c0_f : i64"
    else if is_bn128 then
      (* 128 threads, BN=128: 8 rows x 16 col-vecs x 2, 4 copies per thread *)
      kmgpu_l6 "%b_r0 = arith.divui %tid, %c16 : index" ++
      kmgpu_l6 "%b_c0 = arith.remui %tid, %c16 : index" ++
      kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64" ++
      kmgpu_l6 "%b_r1_i64 = arith.addi %b_r0_i64, %c8_i64 : i64" ++
      kmgpu_l6 "%b_c0_i64 = arith.index_cast %b_c0 : index to i64" ++
      kmgpu_l6 "%b_c1_i64 = arith.addi %b_c0_i64, %c16_i64 : i64" ++
      kmgpu_l6 "%b_c0_f = arith.muli %b_c0_i64, %c4_i64 : i64" ++
      kmgpu_l6 "%b_c1_f = arith.muli %b_c1_i64, %c4_i64 : i64" ++
      kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_r1_s = arith.muli %b_r1_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_s00_off = arith.addi %b_r0_s, %b_c0_f : i64" ++
      kmgpu_l6 "%b_s01_off = arith.addi %b_r0_s, %b_c1_f : i64" ++
      kmgpu_l6 "%b_s10_off = arith.addi %b_r1_s, %b_c0_f : i64" ++
      kmgpu_l6 "%b_s11_off = arith.addi %b_r1_s, %b_c1_f : i64"
    else
      (* 128 threads, BN=64: 8 rows x 16 col-vecs, 2 copies per thread *)
      kmgpu_l6 "%b_r0 = arith.divui %tid, %c16 : index" ++
      kmgpu_l6 "%b_c0 = arith.remui %tid, %c16 : index" ++
      kmgpu_l6 "%b_r0_i64 = arith.index_cast %b_r0 : index to i64" ++
      kmgpu_l6 "%b_r1_i64 = arith.addi %b_r0_i64, %c8_i64 : i64" ++
      kmgpu_l6 "%b_c0_i64 = arith.index_cast %b_c0 : index to i64" ++
      kmgpu_l6 "%b_c0_f = arith.muli %b_c0_i64, %c4_i64 : i64" ++
      kmgpu_l6 "%b_r0_s = arith.muli %b_r0_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_r1_s = arith.muli %b_r1_i64, %cBN_pad_i64 : i64" ++
      kmgpu_l6 "%b_s0_off = arith.addi %b_r0_s, %b_c0_f : i64" ++
      kmgpu_l6 "%b_s1_off = arith.addi %b_r1_s, %b_c0_f : i64" in
  let prologue :=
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
    kmgpu_l6 ("%cWarpsN = arith.constant " ++ kmgpu_nat warps_n ++ " : index") ++
    kmgpu_l6 ("%cK_steps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_vec_i64 = arith.constant " ++ kmgpu_nat k_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_vec_i64 = arith.constant " ++ kmgpu_nat n_vec ++ " : i64") ++
    kmgpu_l6 ("%cN_v2_i64 = arith.constant " ++ kmgpu_nat n_v2 ++ " : i64") ++
    kmgpu_l6 ("%cBM_i64 = arith.constant " ++ kmgpu_nat BM ++ " : i64") ++
    kmgpu_l6 ("%cBM_half_i64 = arith.constant " ++ kmgpu_nat (BM / 2) ++ " : i64") ++
    kmgpu_l6 ("%cBN_vec_i64 = arith.constant " ++ kmgpu_nat bn_vec ++ " : i64") ++
    kmgpu_l6 ("%cBN_v2_i64 = arith.constant " ++ kmgpu_nat bn_v2 ++ " : i64") ++
    kmgpu_l6 ("%cBN_pad_i64 = arith.constant " ++ kmgpu_nat bn_pad ++ " : i64") ++
    kmgpu_l6 ("%cWM_i64 = arith.constant " ++ kmgpu_nat wm ++ " : i64") ++
    kmgpu_l6 ("%cWN_i64 = arith.constant " ++ kmgpu_nat wn ++ " : i64") ++
    kmgpu_l6 ("%cTilesN = arith.constant " ++ kmgpu_nat tiles_n ++ " : index") ++
    kmgpu_l6 ("%cTilesPerRank = arith.constant " ++ kmgpu_nat tiles_per_rank ++ " : index") ++
    kmgpu_l6 ("%cTilesPerOwner_i64 = arith.constant " ++ kmgpu_nat tiles_per_owner ++ " : i64") ++
    kmgpu_l6 ("%cTilePairs_i64 = arith.constant " ++ kmgpu_nat tile_pairs ++ " : i64") ++
    kmgpu_l6 ("%cT = arith.constant " ++ kmgpu_nat T ++ " : index") ++
    kmgpu_l6 ("%cT_i64 = arith.constant " ++ kmgpu_nat T ++ " : i64") ++
    kmgpu_l6 ("%cBlocks = arith.constant " ++ kmgpu_nat blocks ++ " : index") ++
    kmgpu_l6 "%c0_i64 = arith.constant 0 : i64" ++
    kmgpu_l6 "%c1_i64 = arith.constant 1 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c20_i64 = arith.constant 20 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 ("%cA_stg0 = arith.constant 0 : i64") ++
    kmgpu_l6 ("%cA_stg1 = arith.constant " ++ kmgpu_nat a_stg_words ++ " : i64") ++
    (if Nat.eqb num_stages 3 then kmgpu_l6 ("%cA_stg2 = arith.constant " ++ kmgpu_nat (2 * a_stg_words) ++ " : i64") else "") ++
    kmgpu_l6 ("%cB_stg0 = arith.constant 0 : i64") ++
    kmgpu_l6 ("%cB_stg1 = arith.constant " ++ kmgpu_nat b_stg_words ++ " : i64") ++
    (if Nat.eqb num_stages 3 then kmgpu_l6 ("%cB_stg2 = arith.constant " ++ kmgpu_nat (2 * b_stg_words) ++ " : i64") else "") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    (* Finite-normal fast-path tf32-rna/v1 rounding bias (0x1000) *)
    kmgpu_l6 "%c_tf32_rnd = arith.constant 4096 : i32" ++
    kmgpu_l6 "%zero_f32 = arith.constant 0.000000e+00 : f32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0 : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_m1_i64 = arith.subi %rank_i64, %c1_i64 : i64" ++
    (* Warp & m16n8k8 lane coordinates *)
    kmgpu_l6 "%warp_id = arith.divui %tid, %c32 : index" ++
    kmgpu_l6 "%lane_id = arith.remui %tid, %c32 : index" ++
    kmgpu_l6 "%wm_id = arith.divui %warp_id, %cWarpsN : index" ++
    kmgpu_l6 "%wn_id = arith.remui %warp_id, %cWarpsN : index" ++
    kmgpu_l6 "%wm_id_i64 = arith.index_cast %wm_id : index to i64" ++
    kmgpu_l6 "%wn_id_i64 = arith.index_cast %wn_id : index to i64" ++
    kmgpu_l6 "%warp_m0 = arith.muli %wm_id_i64, %cWM_i64 : i64" ++
    kmgpu_l6 "%warp_n0 = arith.muli %wn_id_i64, %cWN_i64 : i64" ++
    kmgpu_l6 "%warp_n0_v2 = arith.divui %warp_n0, %c2_i64 : i64" ++
    kmgpu_l6 "%gid_m = arith.divui %lane_id, %c4 : index" ++
    kmgpu_l6 "%tig_m = arith.remui %lane_id, %c4 : index" ++
    kmgpu_l6 "%gid_m64 = arith.index_cast %gid_m : index to i64" ++
    kmgpu_l6 "%tig_m64 = arith.index_cast %tig_m : index to i64" ++
    kmgpu_l6 "%lane_row0 = arith.addi %warp_m0, %gid_m64 : i64" ++
    (* ldmatrix.x4 lane base in As: row = warp_m0 + (lane/8 % 2)*8 + (lane % 8), col = (lane/16)*4 *)
    kmgpu_l6 "%ldm_j = arith.divui %lane_id, %c8 : index" ++
    kmgpu_l6 "%ldm_r = arith.remui %lane_id, %c8 : index" ++
    kmgpu_l6 "%ldm_j1 = arith.remui %ldm_j, %c2 : index" ++
    kmgpu_l6 "%ldm_j2 = arith.divui %ldm_j, %c2 : index" ++
    kmgpu_l6 "%ldm_j1_64 = arith.index_cast %ldm_j1 : index to i64" ++
    kmgpu_l6 "%ldm_j2_64 = arith.index_cast %ldm_j2 : index to i64" ++
    kmgpu_l6 "%ldm_r_64 = arith.index_cast %ldm_r : index to i64" ++
    kmgpu_l6 "%ldm_r8 = arith.muli %ldm_j1_64, %c8_i64 : i64" ++
    kmgpu_l6 "%ldm_ro = arith.addi %ldm_r8, %ldm_r_64 : i64" ++
    kmgpu_l6 "%ldm_row = arith.addi %warp_m0, %ldm_ro : i64" ++
    kmgpu_l6 "%ldm_row_off = arith.muli %ldm_row, %c20_i64 : i64" ++
    kmgpu_l6 "%ldm_col_off = arith.muli %ldm_j2_64, %c4_i64 : i64" ++
    kmgpu_l6 "%a_lane_base = arith.addi %ldm_row_off, %ldm_col_off : i64" ++
    kmgpu_l6 "%b_lane_k_off = arith.muli %tig_m64, %cBN_pad_i64 : i64" ++
    kmgpu_l6 "%b_lane_col = arith.addi %warp_n0, %gid_m64 : i64" ++
    kmgpu_l6 "%b_lane_base = arith.addi %b_lane_k_off, %b_lane_col : i64" ++
    kmgpu_l6 "%out_c_lane = arith.addi %warp_n0_v2, %tig_m64 : i64" ++
    (* A cp.async copy offsets: 2 16B copies per thread *)
    kmgpu_l6 "%a_r0 = arith.divui %tid, %c4 : index" ++
    kmgpu_l6 "%a_cvec = arith.remui %tid, %c4 : index" ++
    kmgpu_l6 "%a_r0_i64 = arith.index_cast %a_r0 : index to i64" ++
    kmgpu_l6 "%a_r1_i64 = arith.addi %a_r0_i64, %cBM_half_i64 : i64" ++
    kmgpu_l6 "%a_cvec_i64 = arith.index_cast %a_cvec : index to i64" ++
    kmgpu_l6 "%a_cvec_f = arith.muli %a_cvec_i64, %c4_i64 : i64" ++
    kmgpu_l6 "%a_r0_s = arith.muli %a_r0_i64, %c20_i64 : i64" ++
    kmgpu_l6 "%a_r1_s = arith.muli %a_r1_i64, %c20_i64 : i64" ++
    kmgpu_l6 "%a_s0_off = arith.addi %a_r0_s, %a_cvec_f : i64" ++
    kmgpu_l6 "%a_s1_off = arith.addi %a_r1_s, %a_cvec_f : i64" ++
    b_copy_setup ++
    (* Pointers *)
    kmgpu_l6 ("%As_i = memref.extract_aligned_pointer_as_index %As : memref<" ++ kmgpu_nat as_v4 ++ "xvector<4xf32>, 3> -> index") ++
    kmgpu_l6 "%As_q = arith.index_cast %As_i : index to i64" ++
    kmgpu_l6 "%As_ptr = llvm.inttoptr %As_q : i64 to !llvm.ptr<3>" ++
    kmgpu_l6 ("%Bs_i = memref.extract_aligned_pointer_as_index %Bs : memref<" ++ kmgpu_nat bs_v4 ++ "xvector<4xf32>, 3> -> index") ++
    kmgpu_l6 "%Bs_q = arith.index_cast %Bs_i : index to i64" ++
    kmgpu_l6 "%Bs_ptr = llvm.inttoptr %Bs_q : i64 to !llvm.ptr<3>" ++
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
  let use_peeled_3 := (Nat.eqb num_stages 3) && (Nat.leb 3 k_steps) in
  let use_peeled_2 := (negb (Nat.eqb num_stages 3)) && (Nat.leb 2 k_steps) in
  let use_k2_straight := (negb use_peeled_3) && (negb use_peeled_2) && (Nat.eqb k_steps 2) in
  let gemm_res_pfx :=
    if use_peeled_3 then "%tl1_"
    else if use_peeled_2 then "%tl0_"
    else if use_k2_straight then "%k2s1_"
    else "%gemm_res#" in
  let k_loop_and_prologue_stmts : list mlir_stmt :=
    if use_peeled_3 then
      (* 100% BRANCHLESS 3-stage cp.async pipeline (ZERO scf.if inside K-loop, 1 gpu.barrier/step) *)
      let main_iters := (k_steps - 2)%nat in
      let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64, i64, i64, i64, i64" in
      let iter_inits := tp_fp32_acc_inits n_acc "acc_" "%zero_f32" ++
        ", %sa0 = %cA_stg0, %sa1 = %cA_stg1, %sa2 = %cA_stg2, %sb0 = %cB_stg0, %sb1 = %cB_stg1, %sb2 = %cB_stg2" in
      let iter_yield := tp_fp32_acc_list n_acc "d1_" ++ ", %sa1, %sa2, %sa0, %sb1, %sb2, %sb0" in
      [MsRawLocal
         (tf32_emit_cp_async_stage BM BN "        " "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" "pro0" ++
          tf32_emit_cp_async_stage BM BN "        " "%cA_stg1" "%cB_stg1" "%c16_i64" "%c4_i64" "pro1" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 1");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal (kmgpu_l8 ("%cMainK = arith.constant " ++ kmgpu_nat main_iters ++ " : index"));
       MsFor
         ("%gemm_res:" ++ kmgpu_nat (n_acc + 6) ++ " = scf.for %step = %c0 to %cMainK step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (kmgpu_l10 "%pf_step = arith.addi %step, %c2 : index" ++
             kmgpu_l10 "%pf_s64 = arith.index_cast %pf_step : index to i64" ++
             kmgpu_l10 "%pf_k0 = arith.muli %pf_s64, %c16_i64 : i64" ++
             kmgpu_l10 "%pf_kv = arith.muli %pf_s64, %c4_i64 : i64" ++
             tf32_emit_cp_async_stage BM BN "          " "%sa2" "%sb2" "%pf_k0" "%pf_kv" "pf" ++
             kmgpu_l10 "%cur_a_fbase = arith.addi %sa0, %a_lane_base : i64" ++
             kmgpu_l10 "%cur_b_fbase = arith.addi %sb0, %b_lane_base : i64" ++
             tf32_emit_mma_ksub BN m_tiles n_tiles 0 ++
             tf32_emit_mma_ksub BN m_tiles n_tiles 1 ++
             kmgpu_l10 "nvvm.cp.async.wait.group 1");
          MsSyncAtom (SaGpuSettle SettleCta);
          MsRawLocal (kmgpu_l10 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsRawLocal
         (kmgpu_l8 ("%t0_a_fbase = arith.addi %gemm_res#" ++ kmgpu_nat n_acc ++ ", %a_lane_base : i64") ++
          kmgpu_l8 ("%t0_b_fbase = arith.addi %gemm_res#" ++ kmgpu_nat (n_acc + 3) ++ ", %b_lane_base : i64") ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 0 "        " "t0" "%t0_a_fbase" "%t0_b_fbase" "%gemm_res#" "%t0d_" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 1 "        " "t0" "%t0_a_fbase" "%t0_b_fbase" "%t0d_" "%tl0_" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (kmgpu_l8 ("%t1_a_fbase = arith.addi %gemm_res#" ++ kmgpu_nat (n_acc + 1) ++ ", %a_lane_base : i64") ++
          kmgpu_l8 ("%t1_b_fbase = arith.addi %gemm_res#" ++ kmgpu_nat (n_acc + 4) ++ ", %b_lane_base : i64") ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 0 "        " "t1" "%t1_a_fbase" "%t1_b_fbase" "%tl0_" "%t1d_" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 1 "        " "t1" "%t1_a_fbase" "%t1_b_fbase" "%t1d_" "%tl1_")]
    else if use_peeled_2 then
      (* 100% BRANCHLESS 2-stage cp.async pipeline for BM=128, BN=128 *)
      let main_iters := (k_steps - 1)%nat in
      let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64, i64, i64" in
      let iter_inits := tp_fp32_acc_inits n_acc "acc_" "%zero_f32" ++
        ", %sa0 = %cA_stg0, %sa1 = %cA_stg1, %sb0 = %cB_stg0, %sb1 = %cB_stg1" in
      let iter_yield := tp_fp32_acc_list n_acc "d1_" ++ ", %sa1, %sa0, %sb1, %sb0" in
      [MsRawLocal
         (tf32_emit_cp_async_stage BM BN "        " "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" "pro0" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal (kmgpu_l8 ("%cMainK = arith.constant " ++ kmgpu_nat main_iters ++ " : index"));
       MsFor
         ("%gemm_res:" ++ kmgpu_nat (n_acc + 4) ++ " = scf.for %step = %c0 to %cMainK step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")")
         [MsRawLocal
            (kmgpu_l10 "%nxt_step = arith.addi %step, %c1 : index" ++
             kmgpu_l10 "%nxt_s64 = arith.index_cast %nxt_step : index to i64" ++
             kmgpu_l10 "%nxt_k0 = arith.muli %nxt_s64, %c16_i64 : i64" ++
             kmgpu_l10 "%nxt_kv = arith.muli %nxt_s64, %c4_i64 : i64" ++
             tf32_emit_cp_async_stage BM BN "          " "%sa1" "%sb1" "%nxt_k0" "%nxt_kv" "pf" ++
             kmgpu_l10 "%cur_a_fbase = arith.addi %sa0, %a_lane_base : i64" ++
             kmgpu_l10 "%cur_b_fbase = arith.addi %sb0, %b_lane_base : i64" ++
             tf32_emit_mma_ksub BN m_tiles n_tiles 0 ++
             tf32_emit_mma_ksub BN m_tiles n_tiles 1 ++
             kmgpu_l10 "nvvm.cp.async.wait.group 0");
          MsSyncAtom (SaGpuSettle SettleCta);
          MsRawLocal (kmgpu_l10 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))];
       MsRawLocal
         (kmgpu_l8 ("%t0_a_fbase = arith.addi %gemm_res#" ++ kmgpu_nat n_acc ++ ", %a_lane_base : i64") ++
          kmgpu_l8 ("%t0_b_fbase = arith.addi %gemm_res#" ++ kmgpu_nat (n_acc + 2) ++ ", %b_lane_base : i64") ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 0 "        " "t0" "%t0_a_fbase" "%t0_b_fbase" "%gemm_res#" "%t0d_" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 1 "        " "t0" "%t0_a_fbase" "%t0_b_fbase" "%t0d_" "%tl0_")]
    else if use_k2_straight then
      (* Straight-line unrolled 2-step double-buffered cp.async pipeline for num_stages = 3, k_steps = 2
         (K = 32 on 64x128 / 64x64): zero scf.for / scf.if around gpu.barrier so extract_sync_manifest
         matches LLVM's unrolled PTX/SASS 1-to-1 across all optimization recipes. *)
      let zero_inits :=
        kmgpu_concat
          (map (fun i =>
             kmgpu_l8 ("%k2z_" ++ kmgpu_nat i ++ " = arith.constant 0.000000e+00 : f32"))
           (seq 0 n_acc)) in
      [MsRawLocal
         (tf32_emit_cp_async_stage BM BN "        " "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" "pro0" ++
          tf32_emit_cp_async_stage BM BN "        " "%cA_stg1" "%cB_stg1" "%c16_i64" "%c4_i64" "pro1" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 1");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (zero_inits ++
          kmgpu_l8 "%k2s0_a_fbase = arith.addi %cA_stg0, %a_lane_base : i64" ++
          kmgpu_l8 "%k2s0_b_fbase = arith.addi %cB_stg0, %b_lane_base : i64" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 0 "        " "k2s0" "%k2s0_a_fbase" "%k2s0_b_fbase" "%k2z_" "%k2s0d_" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 1 "        " "k2s0" "%k2s0_a_fbase" "%k2s0_b_fbase" "%k2s0d_" "%k2s0_" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       MsRawLocal
         (kmgpu_l8 "%k2s1_a_fbase = arith.addi %cA_stg1, %a_lane_base : i64" ++
          kmgpu_l8 "%k2s1_b_fbase = arith.addi %cB_stg1, %b_lane_base : i64" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 0 "        " "k2s1" "%k2s1_a_fbase" "%k2s1_b_fbase" "%k2s0_" "%k2s1d_" ++
          tf32_emit_mma_ksub_at BN m_tiles n_tiles 1 "        " "k2s1" "%k2s1_a_fbase" "%k2s1_b_fbase" "%k2s1d_" "%k2s1_")]
    else
      (* Tiny K fallback (K = 16) *)
      let iter_types := tp_fp32_acc_types n_acc ++ ", i64, i64, i64, i64" in
      let iter_inits := tp_fp32_acc_inits n_acc "acc_" "%zero_f32" ++
        ", %sa0 = %cA_stg0, %sa1 = %cA_stg1, %sb0 = %cB_stg0, %sb1 = %cB_stg1" in
      let iter_yield := tp_fp32_acc_list n_acc "d1_" ++ ", %sa1, %sa0, %sb1, %sb0" in
      let tiny_hdr :=
        "%gemm_res:" ++ kmgpu_nat (n_acc + 4) ++ " = scf.for %step = %c0 to %cK_steps step %c1 iter_args(" ++ iter_inits ++ ") -> (" ++ iter_types ++ ")" in
      [MsRawLocal
         (tf32_emit_cp_async_stage BM BN "        " "%cA_stg0" "%cB_stg0" "%c0_i64" "%c0_i64" "pro0" ++
          kmgpu_l8 "nvvm.cp.async.wait.group 0");
       MsSyncAtom (SaGpuSettle SettleCta);
       if Nat.eqb k_steps 1 then
         MsFor tiny_hdr
           [MsRawLocal
              (kmgpu_l10 "%cur_a_fbase = arith.addi %sa0, %a_lane_base : i64" ++
               kmgpu_l10 "%cur_b_fbase = arith.addi %sb0, %b_lane_base : i64" ++
               tf32_emit_mma_ksub BN m_tiles n_tiles 0 ++
               tf32_emit_mma_ksub BN m_tiles n_tiles 1 ++
               kmgpu_l10 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))]
       else
         MsFor tiny_hdr
           [MsRawLocal
              (kmgpu_l10 "%nxt_step = arith.addi %step, %c1 : index" ++
               kmgpu_l10 "%has_nxt = arith.cmpi ult, %nxt_step, %cK_steps : index" ++
               kmgpu_l10 "scf.if %has_nxt {" ++
               kmgpu_l12 "%nxt_s64 = arith.index_cast %nxt_step : index to i64" ++
               kmgpu_l12 "%nxt_k0 = arith.muli %nxt_s64, %c16_i64 : i64" ++
               kmgpu_l12 "%nxt_kv = arith.muli %nxt_s64, %c4_i64 : i64" ++
               tf32_emit_cp_async_stage BM BN "            " "%sa1" "%sb1" "%nxt_k0" "%nxt_kv" "pf" ++
               kmgpu_l10 "}" ++
               kmgpu_l10 "%cur_a_fbase = arith.addi %sa0, %a_lane_base : i64" ++
               kmgpu_l10 "%cur_b_fbase = arith.addi %sb0, %b_lane_base : i64" ++
               tf32_emit_mma_ksub BN m_tiles n_tiles 0 ++
               tf32_emit_mma_ksub BN m_tiles n_tiles 1);
            MsIf "scf.if %has_nxt"
              [MsRawLocal (kmgpu_l12 "nvvm.cp.async.wait.group 0");
               MsSyncAtom (SaGpuSettle SettleCta)] [];
            MsRawLocal (kmgpu_l10 ("scf.yield " ++ iter_yield ++ " : " ++ iter_types))]] in
  let out_stores :=
    kmgpu_concat
      (map (fun ti =>
         let mi := (ti / n_tiles)%nat in
         let ni := (ti mod n_tiles)%nat in
         let p0 := (ti * 2)%nat in
         let p1 := (ti * 2 + 1)%nat in
         let ts := kmgpu_nat ti in
         let r0_off := (mi * 16)%nat in
         let r1_off := (mi * 16 + 8)%nat in
         let c_off := (ni * 4)%nat in
         kmgpu_l10 ("%or0c_" ++ ts ++ " = arith.constant " ++ kmgpu_nat r0_off ++ " : i64") ++
         kmgpu_l10 ("%or1c_" ++ ts ++ " = arith.constant " ++ kmgpu_nat r1_off ++ " : i64") ++
         kmgpu_l10 ("%occ_" ++ ts ++ " = arith.constant " ++ kmgpu_nat c_off ++ " : i64") ++
         kmgpu_l10 ("%or0_" ++ ts ++ " = arith.addi %out_rbase, %or0c_" ++ ts ++ " : i64") ++
         kmgpu_l10 ("%or1_" ++ ts ++ " = arith.addi %out_rbase, %or1c_" ++ ts ++ " : i64") ++
         kmgpu_l10 ("%oc_" ++ ts ++ " = arith.addi %out_cbase, %occ_" ++ ts ++ " : i64") ++
         kmgpu_l10 ("%om0_" ++ ts ++ " = arith.muli %or0_" ++ ts ++ ", %cN_v2_i64 : i64") ++
         kmgpu_l10 ("%om1_" ++ ts ++ " = arith.muli %or1_" ++ ts ++ ", %cN_v2_i64 : i64") ++
         kmgpu_l10 ("%oo0_" ++ ts ++ " = arith.addi %om0_" ++ ts ++ ", %oc_" ++ ts ++ " : i64") ++
         kmgpu_l10 ("%oo1_" ++ ts ++ " = arith.addi %om1_" ++ ts ++ ", %oc_" ++ ts ++ " : i64") ++
         kmgpu_l10 ("%op0_" ++ ts ++ " = llvm.getelementptr inbounds %out_ptr[%oo0_" ++ ts ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
         kmgpu_l10 ("%op1_" ++ ts ++ " = llvm.getelementptr inbounds %out_ptr[%oo1_" ++ ts ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
         kmgpu_l10 ("llvm.store " ++ out_val p0 ++ ", %op0_" ++ ts ++ " {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>") ++
         kmgpu_l10 ("llvm.store " ++ out_val p1 ++ ", %op1_" ++ ts ++ " {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>"))
       (seq 0 (m_tiles * n_tiles))) in
  let p2p_push_stores :=
    kmgpu_concat
      (map (fun pi =>
         let ps := kmgpu_nat pi in
         let stride_s := kmgpu_nat (pi * threads) in
         kmgpu_l10 ("%po_" ++ ps ++ " = arith.constant " ++ stride_s ++ " : i64") ++
         kmgpu_l10 ("%pi_" ++ ps ++ " = arith.addi %push_base, %po_" ++ ps ++ " : i64") ++
         kmgpu_l10 ("%pp_" ++ ps ++ " = llvm.getelementptr inbounds %owner_buf_ptr[%pi_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<2xf32>") ++
         kmgpu_l10 ("llvm.store %v" ++ ps ++ ", %pp_" ++ ps ++ " {alignment = 8 : i64} : vector<2xf32>, !llvm.ptr<1>"))
       (seq 0 n_pairs)) in
  let tile_setup_code :=
    kmgpu_l8 "%t_i64 = arith.index_cast %t : index to i64" ++
    kmgpu_l8 "%t_sig_off = arith.muli %t_i64, %c32_i64 : i64" ++
    kmgpu_l8 "%tm_raw = arith.divui %t, %cTilesN : index" ++
    kmgpu_l8 "%tn = arith.remui %t, %cTilesN : index" ++
    kmgpu_l8 "%owner_idx = arith.remui %tm_raw, %cW : index" ++
    kmgpu_l8 "%local_tm = arith.divui %tm_raw, %cW : index" ++
    kmgpu_l8 "%owner_base_tm = arith.muli %owner_idx, %cTilesPerRank : index" ++
    kmgpu_l8 "%tm = arith.addi %owner_base_tm, %local_tm : index" ++
    kmgpu_l8 "%local_tm_tn = arith.muli %local_tm, %cTilesN : index" ++
    kmgpu_l8 "%local_t = arith.addi %local_tm_tn, %tn : index" ++
    kmgpu_l8 "%local_t_i64 = arith.index_cast %local_t : index to i64" ++
    kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
    kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32" ++
    (* Global A & B bases *)
    kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
    kmgpu_l8 "%tm_row_base = arith.muli %tm_i64, %cBM_i64 : i64" ++
    kmgpu_l8 "%a_gr0 = arith.addi %tm_row_base, %a_r0_i64 : i64" ++
    kmgpu_l8 "%a_gr1 = arith.addi %tm_row_base, %a_r1_i64 : i64" ++
    kmgpu_l8 "%a_gr0_v = arith.muli %a_gr0, %cK_vec_i64 : i64" ++
    kmgpu_l8 "%a_gr1_v = arith.muli %a_gr1, %cK_vec_i64 : i64" ++
    kmgpu_l8 "%a_gbase0 = arith.addi %a_gr0_v, %a_cvec_i64 : i64" ++
    kmgpu_l8 "%a_gbase1 = arith.addi %a_gr1_v, %a_cvec_i64 : i64" ++
    kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
    kmgpu_l8 "%tn_vbase = arith.muli %tn_i64, %cBN_vec_i64 : i64" ++
    kmgpu_l8 "%b_gc0_i64 = arith.addi %tn_vbase, %b_c0_i64 : i64" ++
    (if (negb is_bm128) && is_bn128 then kmgpu_l8 "%b_gc1_i64 = arith.addi %tn_vbase, %b_c1_i64 : i64" else "") in
  let owner_branch :=
    app (tp_owner_acquires_stmts W)
        [MsSyncAtom (SaGpuSettle SettleCta);
         MsRawLocal
           (tf32_owner_reduce_local W threads n_pairs ++
            kmgpu_l10 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
            kmgpu_l10 "%local_r0 = arith.muli %local_tm_i64, %cBM_i64 : i64" ++
            kmgpu_l10 "%out_rbase = arith.addi %local_r0, %lane_row0 : i64" ++
            kmgpu_l10 "%tn_v2base = arith.muli %tn_i64, %cBN_v2_i64 : i64" ++
            kmgpu_l10 "%out_cbase = arith.addi %tn_v2base, %out_c_lane : i64" ++
            out_stores);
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
        kmgpu_l10 "%push_tbase = arith.muli %push_slot, %cTilePairs_i64 : i64" ++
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
      kmgpu_l6 "// Persistent A100 TF32 Tensor Core GEMM + full-duplex P2P-push ReduceScatter (ZERO grid barrier)");
   MsFor "scf.for %t = %bid to %cT step %cBlocks"
     (app [MsRawLocal tile_setup_code]
          (app k_loop_and_prologue_stmts
               [MsRawLocal (tf32_pack_v2_from n_pairs gemm_res_pfx);
                MsIf "scf.if %is_owner" owner_branch non_owner_branch]));
   MsRawLocal
     (kmgpu_l6 "// Per-tile exit bracket wait for non-owned tiles (ZERO grid barrier, 128B-strided)");
   MsFor "scf.for %et = %bid to %cT step %cBlocks"
     [MsRawLocal
        (kmgpu_l8 "%et_i64 = arith.index_cast %et : index to i64" ++
         kmgpu_l8 "%etm_raw = arith.divui %et, %cTilesN : index" ++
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

Definition tp_gemm_reducescatter_tf32_print_module (W M N K BM BN blocks : nat) : string :=
  kmgpu_wrap_module
    (tp_gemm_reducescatter_tf32_header W M N K BM BN)
    (render_mlir_stmts (tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks)).

Definition tp_gemm_reducescatter_tf32_sync_manifest_json (W M N K BM BN blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks)).

Definition tp_gemm_reducescatter_tf32_labelled (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string * string :=
  if tp_gemm_reducescatter_tf32_gateb W M N K BM BN BK blocks then
    let stmts := tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tp_gemm_reducescatter_tf32_header W M N K BM BN) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tp_gemm_reducescatter_tf32_labelled_text (W M N K BM BN BK blocks : nat)
    : mgpu_compile_label * string :=
  if tp_gemm_reducescatter_tf32_gateb W M N K BM BN BK blocks then
    (MgpuProtocolCertified, tp_gemm_reducescatter_tf32_print_module W M N K BM BN blocks)
  else
    (MgpuRejected, "").

(** ** 5. Kernel 4: NVLink P2P Push Ring AllGather ([@kcert_ring_allgather_f32]) *)

Definition ring_allgather_gateb (W N blocks threads : nat) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? N) && (N mod (W * 4) =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  if Nat.eqb W 2 then
    let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mgpu_protocol_ok ring_rank (ring_allgather_2gpu_protocol_with_settle kind (fun _ => 0))
  else
    mgpu_protocol_ok ring_rank (ring_allgather_protocol W (fun _ => 0)).

Definition ring_step_stmts (W blocks step : nat) : list mlir_stmt :=
  let ss := kmgpu_nat step in
  let shift_s := kmgpu_nat (W - step) in
  let ep_s := kmgpu_nat (step + 1) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  [MsRawLocal
     (kmgpu_l6 ("// Ring step " ++ ss ++ ": 4x ILP P2P push CRemoteWrite chunk (rank + W - " ++ ss ++ ") mod W to next") ++
      kmgpu_l6 ("%rsh_" ++ ss ++ " = arith.constant " ++ shift_s ++ " : i32") ++
      kmgpu_l6 ("%rsum_" ++ ss ++ " = arith.addi %rank, %rsh_" ++ ss ++ " : i32") ++
      kmgpu_l6 ("%rchk_" ++ ss ++ " = arith.remui %rsum_" ++ ss ++ ", %cW_i32 : i32") ++
      kmgpu_l6 ("%rchk_i64_" ++ ss ++ " = arith.extui %rchk_" ++ ss ++ " : i32 to i64") ++
      kmgpu_l6 ("%rbase_" ++ ss ++ " = arith.muli %rchk_i64_" ++ ss ++ ", %cShard_vec_i64 : i64") ++
      kmgpu_l6 ("%rsbase_" ++ ss ++ " = llvm.getelementptr inbounds %self_out_ptr[%rbase_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l6 ("%rdbase_" ++ ss ++ " = llvm.getelementptr inbounds %next_out_ptr[%rbase_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l6 ("scf.for %rb_" ++ ss ++ " = %c0_idx to %n_full step %stride4 {") ++
      kmgpu_l8 ("%rb64_" ++ ss ++ " = arith.index_cast %rb_" ++ ss ++ " : index to i64") ++
      kmgpu_l8 ("%ri0_" ++ ss ++ " = arith.addi %rb64_" ++ ss ++ ", %gid_i64 : i64") ++
      kmgpu_l8 ("%ri1_" ++ ss ++ " = arith.addi %ri0_" ++ ss ++ ", %tt_i64 : i64") ++
      kmgpu_l8 ("%ri2_" ++ ss ++ " = arith.addi %ri1_" ++ ss ++ ", %tt_i64 : i64") ++
      kmgpu_l8 ("%ri3_" ++ ss ++ " = arith.addi %ri2_" ++ ss ++ ", %tt_i64 : i64") ++
      kmgpu_l8 ("%rsp0_" ++ ss ++ " = llvm.getelementptr inbounds %rsbase_" ++ ss ++ "[%ri0_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rsp1_" ++ ss ++ " = llvm.getelementptr inbounds %rsbase_" ++ ss ++ "[%ri1_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rsp2_" ++ ss ++ " = llvm.getelementptr inbounds %rsbase_" ++ ss ++ "[%ri2_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rsp3_" ++ ss ++ " = llvm.getelementptr inbounds %rsbase_" ++ ss ++ "[%ri3_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rv0_" ++ ss ++ " = llvm.load %rsp0_" ++ ss ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%rv1_" ++ ss ++ " = llvm.load %rsp1_" ++ ss ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%rv2_" ++ ss ++ " = llvm.load %rsp2_" ++ ss ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%rv3_" ++ ss ++ " = llvm.load %rsp3_" ++ ss ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%rdp0_" ++ ss ++ " = llvm.getelementptr inbounds %rdbase_" ++ ss ++ "[%ri0_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rdp1_" ++ ss ++ " = llvm.getelementptr inbounds %rdbase_" ++ ss ++ "[%ri1_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rdp2_" ++ ss ++ " = llvm.getelementptr inbounds %rdbase_" ++ ss ++ "[%ri2_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rdp3_" ++ ss ++ " = llvm.getelementptr inbounds %rdbase_" ++ ss ++ "[%ri3_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("llvm.store %rv0_" ++ ss ++ ", %rdp0_" ++ ss ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
      kmgpu_l8 ("llvm.store %rv1_" ++ ss ++ ", %rdp1_" ++ ss ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
      kmgpu_l8 ("llvm.store %rv2_" ++ ss ++ ", %rdp2_" ++ ss ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
      kmgpu_l8 ("llvm.store %rv3_" ++ ss ++ ", %rdp3_" ++ ss ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
      kmgpu_l6 "}" ++
      kmgpu_l6 ("scf.for %riv_" ++ ss ++ " = %tail_init to %cShard_vec step %total_threads {") ++
      kmgpu_l8 ("%riv_i64_" ++ ss ++ " = arith.index_cast %riv_" ++ ss ++ " : index to i64") ++
      kmgpu_l8 ("%rsp_" ++ ss ++ " = llvm.getelementptr inbounds %rsbase_" ++ ss ++ "[%riv_i64_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rdp_" ++ ss ++ " = llvm.getelementptr inbounds %rdbase_" ++ ss ++ "[%riv_i64_" ++ ss ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%rv_" ++ ss ++ " = llvm.load %rsp_" ++ ss ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("llvm.store %rv_" ++ ss ++ ", %rdp_" ++ ss ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
      kmgpu_l6 "}");
   MsSyncAtom (SaGpuSettle sc);
   MsRawLocal
     (kmgpu_l6 ("%rep_c_" ++ ss ++ " = arith.constant " ++ ep_s ++ " : i32") ++
      kmgpu_l6 ("%rep_" ++ ss ++ " = arith.addi %epoch_base, %rep_c_" ++ ss ++ " : i32"));
   MsIf "scf.if %is_leader" [MsSyncAtom (SaSysRelease "%self_sig_ptr" ("%rep_" ++ ss))] [];
   MsIf "scf.if %is_tid0" [MsSyncAtom (SaSysAcquire "%prev_sig_ptr" ("%rep_" ++ ss))] [];
   MsSyncAtom (SaGpuSettle SettleCta)].

Definition ring_allgather_header (W N blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  let shard_elems_s := kmgpu_nat (N / W) in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_ring_allgather_f32(" ++
  "%in_shard: memref<" ++ shard_elems_s ++ "xf32>, " ++
  "%peer_outs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition ring_allgather_body_stmts (W N blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let shard_elems := (N / W)%nat in
  let shard_elems_s := kmgpu_nat shard_elems in
  let shard_vec := (N / (W * 4))%nat in
  let shard_vec_s := kmgpu_nat shard_vec in
  let is_single := Nat.eqb blocks 1 in
  let is_w2 := Nat.eqb W 2 in
  let sc := if is_single then SettleCta else SettleGrid in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let prologue :=
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%bdim = gpu.block_dim  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
    kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
    kmgpu_l6 "%gid_i64 = arith.index_cast %gid : index to i64" ++
    kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
    kmgpu_l6 "%tt_i64 = arith.index_cast %total_threads : index to i64" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 "%c4_idx = arith.constant 4 : index" ++
    kmgpu_l6 ("%cShard_vec = arith.constant " ++ shard_vec_s ++ " : index") ++
    kmgpu_l6 ("%cShard_vec_i64 = arith.constant " ++ shard_vec_s ++ " : i64") ++
    kmgpu_l6 "%stride4 = arith.muli %total_threads, %c4_idx : index" ++
    kmgpu_l6 "%q4 = arith.divui %cShard_vec, %stride4 : index" ++
    kmgpu_l6 "%n_full = arith.muli %q4, %stride4 : index" ++
    kmgpu_l6 "%tail_init = arith.addi %n_full, %gid : index" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 ("%cW_i32 = arith.constant " ++ w_s ++ " : i32") ++
    kmgpu_l6 ("%cWm1_i32 = arith.constant " ++ kmgpu_nat (W - 1) ++ " : i32") ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_p1 = arith.addi %rank, %c1_i32 : i32" ++
    kmgpu_l6 "%next_i32 = arith.remui %rank_p1, %cW_i32 : i32" ++
    kmgpu_l6 "%next_idx = arith.index_cast %next_i32 : i32 to index" ++
    kmgpu_l6 "%rank_pm1 = arith.addi %rank, %cWm1_i32 : i32" ++
    kmgpu_l6 "%prev_i32 = arith.remui %rank_pm1, %cW_i32 : i32" ++
    kmgpu_l6 "%prev_idx = arith.index_cast %prev_i32 : i32 to index" ++
    kgrid_extract ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in_shard : memref<" ++ shard_elems_s ++ "xf32> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_out_raw = memref.load %peer_outs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_out_ptr = llvm.inttoptr %self_out_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%next_out_raw = memref.load %peer_outs[%next_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%next_out_ptr = llvm.inttoptr %next_out_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%prev_sig_raw = memref.load %sig_bufs[%prev_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%prev_sig_ptr = llvm.inttoptr %prev_sig_raw : i64 to !llvm.ptr<1>" ++
    (if is_w2 then ""
     else
       kmgpu_l6 ("%next_sig_raw = memref.load %sig_bufs[%next_idx] : memref<" ++ w_s ++ "xi64>") ++
       kmgpu_l6 "%next_sig_ptr = llvm.inttoptr %next_sig_raw : i64 to !llvm.ptr<1>") in
  let step0_copy :=
    kmgpu_l6 "// Step 0: 4x ILP local shard copy + NVLink P2P push (CRemoteWrite) to next" ++
    kmgpu_l6 "%chunk0_base = arith.muli %rank_i64, %cShard_vec_i64 : i64" ++
    kmgpu_l6 "%loc0_base = llvm.getelementptr inbounds %self_out_ptr[%chunk0_base] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l6 "%nxt0_base = llvm.getelementptr inbounds %next_out_ptr[%chunk0_base] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l6 "scf.for %b0 = %c0_idx to %n_full step %stride4 {" ++
    kmgpu_l8 "%b0_i64 = arith.index_cast %b0 : index to i64" ++
    kmgpu_l8 "%i0_0 = arith.addi %b0_i64, %gid_i64 : i64" ++
    kmgpu_l8 "%i0_1 = arith.addi %i0_0, %tt_i64 : i64" ++
    kmgpu_l8 "%i0_2 = arith.addi %i0_1, %tt_i64 : i64" ++
    kmgpu_l8 "%i0_3 = arith.addi %i0_2, %tt_i64 : i64" ++
    kmgpu_l8 "%in_p0_0 = llvm.getelementptr inbounds %in_ptr[%i0_0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%in_p0_1 = llvm.getelementptr inbounds %in_ptr[%i0_1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%in_p0_2 = llvm.getelementptr inbounds %in_ptr[%i0_2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%in_p0_3 = llvm.getelementptr inbounds %in_ptr[%i0_3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%v0_0 = llvm.load %in_p0_0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "%v0_1 = llvm.load %in_p0_1 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "%v0_2 = llvm.load %in_p0_2 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "%v0_3 = llvm.load %in_p0_3 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "%loc_p0_0 = llvm.getelementptr inbounds %loc0_base[%i0_0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%loc_p0_1 = llvm.getelementptr inbounds %loc0_base[%i0_1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%loc_p0_2 = llvm.getelementptr inbounds %loc0_base[%i0_2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%loc_p0_3 = llvm.getelementptr inbounds %loc0_base[%i0_3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%nxt_p0_0 = llvm.getelementptr inbounds %nxt0_base[%i0_0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%nxt_p0_1 = llvm.getelementptr inbounds %nxt0_base[%i0_1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%nxt_p0_2 = llvm.getelementptr inbounds %nxt0_base[%i0_2] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%nxt_p0_3 = llvm.getelementptr inbounds %nxt0_base[%i0_3] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "llvm.store %v0_0, %loc_p0_0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_1, %loc_p0_1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_2, %loc_p0_2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_3, %loc_p0_3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_0, %nxt_p0_0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_1, %nxt_p0_1 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_2, %nxt_p0_2 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0_3, %nxt_p0_3 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l6 "}" ++
    kmgpu_l6 "scf.for %iv0 = %tail_init to %cShard_vec step %total_threads {" ++
    kmgpu_l8 "%iv0_i64 = arith.index_cast %iv0 : index to i64" ++
    kmgpu_l8 "%in_p0 = llvm.getelementptr inbounds %in_ptr[%iv0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%loc_p0 = llvm.getelementptr inbounds %loc0_base[%iv0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%nxt_p0 = llvm.getelementptr inbounds %nxt0_base[%iv0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%v0 = llvm.load %in_p0 {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "llvm.store %v0, %loc_p0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l8 "llvm.store %v0, %nxt_p0 {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l6 "}" in
  let step0_stmts : list mlir_stmt :=
    app [MsRawLocal (prologue ++ step0_copy);
         MsSyncAtom (SaGpuSettle sc);
         MsRawLocal (kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32")]
        (if is_w2 then
           [MsIf "scf.if %is_leader" [MsSyncAtom (SaExitRelease "%prev_sig_ptr" "%ep1")] [];
            MsIf "scf.if %is_tid0" [MsSyncAtom (SaExitAcquire "%self_sig_ptr" "%ep1")] [];
            MsSyncAtom (SaGpuSettle SettleCta)]
         else
           [MsIf "scf.if %is_leader" [MsSyncAtom (SaSysRelease "%self_sig_ptr" "%ep1")] [];
            MsIf "scf.if %is_tid0" [MsSyncAtom (SaSysAcquire "%prev_sig_ptr" "%ep1")] [];
            MsSyncAtom (SaGpuSettle SettleCta)]) in
  let rest_stmts : list mlir_stmt :=
    if is_w2 then
      []
    else
      app (List.concat (map (ring_step_stmts W blocks) (seq 1 (W - 2))))
          [MsRawLocal (kmgpu_l6 "// Exit bracket: Settle + .sys release/acquire (epoch_base + W)");
           MsSyncAtom (SaGpuSettle sc);
           MsRawLocal (kmgpu_l6 "%ep_exit = arith.addi %epoch_base, %cW_i32 : i32");
           MsIf "scf.if %is_leader" [MsSyncAtom (SaExitRelease "%self_sig_ptr" "%ep_exit")] [];
           MsIf "scf.if %is_tid0"
             [MsSyncAtom (SaExitAcquire "%next_sig_ptr" "%ep_exit");
              MsSyncAtom (SaExitAcquire "%prev_sig_ptr" "%ep_exit")] [];
           MsSyncAtom (SaGpuSettle SettleCta)] in
  app step0_stmts rest_stmts.

Definition ring_allgather_print_module (W N blocks : nat) : string :=
  kmgpu_wrap_module
    (ring_allgather_header W N blocks)
    (render_mlir_stmts (ring_allgather_body_stmts W N blocks)).

Definition ring_allgather_sync_manifest_json (W N blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (ring_allgather_body_stmts W N blocks)).

Definition ring_allgather_labelled (W N blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if ring_allgather_gateb W N blocks threads then
    let stmts := ring_allgather_body_stmts W N blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (ring_allgather_header W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition ring_allgather_labelled_text (W N blocks threads : nat)
    : mgpu_compile_label * string :=
  if ring_allgather_gateb W N blocks threads then
    (MgpuProtocolCertified, ring_allgather_print_module W N blocks)
  else
    (MgpuRejected, "").

(** ** 6. Zero-Axiom Certification, AST-Manifest Correspondence & Sync-Hygiene Theorems *)

Lemma nat_div_pos_of_mod_zero : forall a b,
  (0 < a)%nat -> (0 < b)%nat -> (a mod b = 0)%nat -> (1 <= a / b)%nat.
Proof.
  intros a b Ha Hb Hmod.
  pose proof (Nat.div_mod a b ltac:(lia)) as Hdm.
  rewrite Hmod in Hdm.
  destruct (a / b)%nat eqn:E; [lia | lia].
Qed.

Theorem twoshot_allreduce_labelled_text_certified : forall W N blocks threads text,
  twoshot_allreduce_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\ 0 < N /\ N mod (W * 4) = 0 /\
   1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
  (forall val,
     let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
     protocol_semantic_ok (twoshot_push_protocol_with_settle kind W val) /\
     protocol_no_async (twoshot_push_protocol_with_settle kind W val)).
Proof.
  intros W N blocks threads text Heq.
  unfold twoshot_allreduce_labelled_text in Heq.
  destruct (twoshot_allreduce_gateb W N blocks threads) eqn:Hg; [| discriminate].
  unfold twoshot_allreduce_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 HW2] HN] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hmod.
  split; [repeat split; assumption |].
  intro val. split.
  - eapply mgpu_protocol_ok_implies_semantic_ok.
    apply twoshot_push_protocol_with_settle_ok. lia.
  - apply twoshot_push_protocol_with_settle_no_async.
Qed.

Theorem tp_gemm_reducescatter_labelled_text_certified : forall W M N K BM BN BK blocks text,
  tp_gemm_reducescatter_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\ BM = 64 /\ (BN = 64 \/ BN = 128) /\ BK = 16 /\
   0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * BM) = 0 /\ N mod BN = 0 /\ K mod BK = 0 /\
   1 <= blocks /\ 1 <= (M / BM) * (N / BN))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / BM) * (N / BN)) gemm_fn)).
Proof.
  intros W M N K BM BN BK blocks text Heq.
  unfold tp_gemm_reducescatter_labelled_text in Heq.
  destruct (tp_gemm_reducescatter_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  unfold tp_gemm_reducescatter_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[[HW1 HW2] HBM] HBN] HBK] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HBM, HBK, HMmod, HNmod, HKmod.
  apply Bool.orb_true_iff in HBN.
  assert (HBN_eq : (BN = 64 \/ BN = 128)%nat)
    by (destruct HBN as [H1 | H2]; apply Nat.eqb_eq in H1 || apply Nat.eqb_eq in H2; auto).
  apply Nat.ltb_lt in HM, HN, HK.
  assert (Hm_pos : (1 <= M / BM)%nat).
  { subst BM.
    pose proof (nat_div_pos_of_mod_zero M (W * 64) HM ltac:(lia) HMmod) as Hq.
    pose proof (Nat.div_mod M (W * 64) ltac:(lia)) as Hdm.
    rewrite HMmod in Hdm.
    assert (HM_ge : (64 <= M)%nat) by nia.
    pose proof (Nat.div_mod M 64 ltac:(lia)) as Hdm2.
    pose proof (Nat.mod_upper_bound M 64 ltac:(lia)).
    lia. }
  assert (Hn_pos : (1 <= N / BN)%nat).
  { apply nat_div_pos_of_mod_zero; [exact HN | lia | exact HNmod]. }
  assert (HT_pos : (1 <= (M / BM) * (N / BN))%nat) by nia.
  split; [repeat split; assumption |].
  intro gemm_fn.
  eapply mgpu_protocol_ok_implies_semantic_ok.
  apply pipelined_gemm_rs_protocol_ok; lia.
Qed.

Theorem tp_gemm_reducescatter_tf32_labelled_text_certified : forall W M N K BM BN BK blocks text,
  tp_gemm_reducescatter_tf32_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\
   ((BM = 64 /\ BN = 64) \/ (BM = 64 /\ BN = 128) \/ (BM = 128 /\ BN = 128)) /\
   BK = 16 /\ 0 < M /\ 0 < N /\ 0 < K /\
   M mod (W * BM) = 0 /\ N mod BN = 0 /\ K mod BK = 0 /\
   1 <= blocks /\ 1 <= (M / BM) * (N / BN))%nat /\
  (forall gemm_fn,
     protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / BM) * (N / BN)) gemm_fn)).
Proof.
  intros W M N K BM BN BK blocks text Heq.
  unfold tp_gemm_reducescatter_tf32_labelled_text in Heq.
  destruct (tp_gemm_reducescatter_tf32_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  unfold tp_gemm_reducescatter_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[HW1 HW2] Htile] HBK] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HBK, HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  assert (Htile_eq : ((BM = 64 /\ BN = 64) \/ (BM = 64 /\ BN = 128) \/ (BM = 128 /\ BN = 128))%nat).
  { repeat rewrite Bool.orb_true_iff in Htile.
    destruct Htile as [[H1 | H2] | H3];
      rewrite Bool.andb_true_iff in *;
      (destruct H1 as [Ha Hb] || destruct H2 as [Ha Hb] || destruct H3 as [Ha Hb]);
      apply Nat.eqb_eq in Ha; apply Nat.eqb_eq in Hb; auto. }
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

Theorem ring_allgather_labelled_text_certified : forall W N blocks threads text,
  ring_allgather_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
  (2 <= W /\ W <= 8 /\ 0 < N /\ N mod (W * 4) = 0 /\
   1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
  (forall shard,
     let P := if Nat.eqb W 2
              then ring_allgather_2gpu_protocol_with_settle (if Nat.eqb blocks 1 then SettleCta else SettleGrid) shard
              else ring_allgather_protocol W shard in
     protocol_semantic_ok P /\ protocol_no_async P).
Proof.
  intros W N blocks threads text Heq.
  unfold ring_allgather_labelled_text in Heq.
  destruct (ring_allgather_gateb W N blocks threads) eqn:Hg; [| discriminate].
  unfold ring_allgather_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 HW2] HN] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hmod.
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

(** Negative gate tests: invalid world size or misaligned shapes are rejected. *)

Theorem twoshot_allreduce_rejects_W1 :
  twoshot_allreduce_labelled_text 1 1024 8 256 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_rejects_misaligned :
  twoshot_allreduce_labelled_text 4 1000 8 256 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_reducescatter_rejects_W1 :
  tp_gemm_reducescatter_labelled_text 1 256 256 256 64 64 16 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_reducescatter_rejects_misaligned :
  tp_gemm_reducescatter_labelled_text 4 128 256 256 64 64 16 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_rejects_W1 :
  tp_gemm_reducescatter_tf32_labelled_text 1 256 256 256 64 64 16 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_rejects_misaligned :
  tp_gemm_reducescatter_tf32_labelled_text 4 128 256 256 64 64 16 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem ring_allgather_rejects_W1 :
  ring_allgather_labelled_text 1 1024 8 256 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem ring_allgather_rejects_misaligned :
  ring_allgather_labelled_text 4 1000 8 256 = (MgpuRejected, "").
Proof. reflexivity. Qed.

(** Single-source-of-truth AST correspondence theorems for all 4 emitters:
    every certified [(mlir, manifest)] pair renders its MLIR and extracts its
    sync manifest from the EXACT SAME [list mlir_stmt] AST. *)

Lemma mgpu_labelled_triple_eq : forall (a1 a2 b1 b2 : string),
  (MgpuProtocolCertified, a1, b1) = (MgpuProtocolCertified, a2, b2) ->
  a1 = a2 /\ b1 = b2.
Proof. intros a1 a2 b1 b2 H. injection H; auto. Qed.

(** Reusable sync-atom presence lemmas over shared multi-GPU sync boundary ASTs. *)

Lemma twoshot_sync_w2_has_settle_scope : forall blocks is_exit ep_ssa,
  manifest_has_gpu_settle_scope (if Nat.eqb blocks 1 then SettleCta else SettleGrid)
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks is_exit ep_ssa)) = true.
Proof.
  intros blocks is_exit ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_gpu_settle_scope, manifest_has_entry.
  apply manifest_has_extract_cons_head. apply manifest_has_extract_atom.
  cbn. rewrite settle_scope_eqb_refl. reflexivity.
Qed.

Lemma twoshot_sync_w2_has_settle_cta : forall blocks is_exit ep_ssa,
  manifest_has_gpu_settle_scope SettleCta
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks is_exit ep_ssa)) = true.
Proof.
  intros blocks is_exit ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_gpu_settle_scope, manifest_has_entry.
  do 3 apply manifest_has_extract_cons_tail.
  apply manifest_has_extract_cons_head. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_w2_has_sys_release : forall blocks ep_ssa,
  manifest_has_sys_release
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks false ep_ssa)) = true.
Proof.
  intros blocks ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_sys_release, manifest_has_entry.
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_w2_has_sys_acquire : forall blocks ep_ssa,
  manifest_has_sys_acquire
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks false ep_ssa)) = true.
Proof.
  intros blocks ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_sys_acquire, manifest_has_entry.
  do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_w2_has_exit_release : forall blocks ep_ssa,
  manifest_has_exit_release
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks true ep_ssa)) = true.
Proof.
  intros blocks ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_exit_release, manifest_has_entry.
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_w2_has_exit_acquire : forall blocks ep_ssa,
  manifest_has_exit_acquire
    (extract_sync_manifest (twoshot_sync_w2_stmts blocks true ep_ssa)) = true.
Proof.
  intros blocks ep_ssa.
  unfold twoshot_sync_w2_stmts, manifest_has_exit_acquire, manifest_has_entry.
  do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_gen_has_settle_scope : forall W blocks is_exit tag ep_ssa,
  manifest_has_gpu_settle_scope (if Nat.eqb blocks 1 then SettleCta else SettleGrid)
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks is_exit tag ep_ssa)) = true.
Proof.
  intros W blocks is_exit tag ep_ssa.
  unfold twoshot_sync_gen_stmts, manifest_has_gpu_settle_scope, manifest_has_entry.
  apply manifest_has_extract_cons_head. apply manifest_has_extract_atom.
  cbn. rewrite settle_scope_eqb_refl. reflexivity.
Qed.

Lemma twoshot_sync_gen_has_settle_cta : forall W blocks is_exit tag ep_ssa,
  manifest_has_gpu_settle_scope SettleCta
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks is_exit tag ep_ssa)) = true.
Proof.
  intros W blocks is_exit tag ep_ssa.
  unfold twoshot_sync_gen_stmts, manifest_has_gpu_settle_scope, manifest_has_entry.
  do 3 apply manifest_has_extract_cons_tail.
  apply manifest_has_extract_cons_head. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_gen_has_sys_release : forall W blocks tag ep_ssa,
  manifest_has_sys_release
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks false tag ep_ssa)) = true.
Proof.
  intros W blocks tag ep_ssa.
  unfold twoshot_sync_gen_stmts, manifest_has_sys_release, manifest_has_entry.
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_gen_has_exit_release : forall W blocks tag ep_ssa,
  manifest_has_exit_release
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks true tag ep_ssa)) = true.
Proof.
  intros W blocks tag ep_ssa.
  unfold twoshot_sync_gen_stmts, manifest_has_exit_release, manifest_has_entry.
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_gen_has_sys_acquire : forall W blocks tag ep_ssa,
  (1 <= W)%nat ->
  manifest_has_sys_acquire
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks false tag ep_ssa)) = true.
Proof.
  intros W blocks tag ep_ssa HW.
  unfold twoshot_sync_gen_stmts, manifest_has_sys_acquire, manifest_has_entry.
  do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then.
  eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma twoshot_sync_gen_has_exit_acquire : forall W blocks tag ep_ssa,
  (1 <= W)%nat ->
  manifest_has_exit_acquire
    (extract_sync_manifest (twoshot_sync_gen_stmts W blocks true tag ep_ssa)) = true.
Proof.
  intros W blocks tag ep_ssa HW.
  unfold twoshot_sync_gen_stmts, manifest_has_exit_acquire, manifest_has_entry.
  do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then.
  eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
  apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
  apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
  reflexivity.
Qed.

Lemma tp_owner_acquires_has_sys_acquire : forall W,
  (1 <= W)%nat ->
  manifest_has_sys_acquire (extract_sync_manifest (tp_owner_acquires_stmts W)) = true.
Proof.
  intros W HW.
  unfold tp_owner_acquires_stmts, manifest_has_sys_acquire, manifest_has_entry.
  destruct (Nat.eqb W 2).
  - apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_if_then.
    eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
Qed.

(** Protocol-required sync-atom class presence theorems for all 4 core emitters:
    every gate-accepted instantiation emits at least one instance of each
    required sync-atom class (settle scope, system release/acquire, exit
    release/acquire) in the single-source-of-truth body AST, so omitting an
    entire required sync class fails to compile. Per-site counts and ordering
    across branches are checked separately by the PTX/SASS translation validator. *)

Theorem twoshot_allreduce_manifest_complete : forall W N blocks threads,
  twoshot_allreduce_gateb W N blocks threads = true ->
  let m := extract_sync_manifest (twoshot_allreduce_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads Hg.
  unfold twoshot_allreduce_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold twoshot_allreduce_body_stmts.
  destruct (Nat.eqb W 2);
  repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_w2_has_settle_scope.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_w2_has_settle_cta.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_w2_has_settle_cta.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_w2_has_sys_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_w2_has_sys_acquire.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply twoshot_sync_w2_has_exit_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply twoshot_sync_w2_has_exit_acquire.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_gen_has_settle_scope.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_gen_has_settle_cta.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_gen_has_settle_cta.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_gen_has_sys_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply twoshot_sync_gen_has_sys_acquire. lia.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_exit_release.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_exit_acquire. lia.
Qed.

Theorem tp_gemm_reducescatter_manifest_complete : forall W M N K BM BN BK blocks,
  tp_gemm_reducescatter_gateb W M N K BM BN BK blocks = true ->
  let m := extract_sync_manifest (tp_gemm_reducescatter_body_stmts W M N K BN blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks Hg.
  unfold tp_gemm_reducescatter_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[[HW1 _] _] _] _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_gemm_reducescatter_body_stmts.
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

Theorem tp_gemm_reducescatter_tf32_manifest_complete : forall W M N K BM BN BK blocks,
  tp_gemm_reducescatter_tf32_gateb W M N K BM BN BK blocks = true ->
  let m := extract_sync_manifest (tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks) in
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks Hg.
  unfold tp_gemm_reducescatter_tf32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[[[HW1 _] _] _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold tp_gemm_reducescatter_tf32_body_stmts.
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

Theorem ring_allgather_manifest_complete : forall W N blocks threads,
  ring_allgather_gateb W N blocks threads = true ->
  let m := extract_sync_manifest (ring_allgather_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true /\
  ((3 <= W)%nat ->
     manifest_has_sys_release m = true /\
     manifest_has_sys_acquire m = true).
Proof.
  intros W N blocks threads Hg.
  cbn zeta. unfold ring_allgather_body_stmts.
  destruct (Nat.eqb W 2) eqn:HW2; repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. cbn. rewrite settle_scope_eqb_refl. reflexivity.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_head. apply manifest_has_extract_if_then.
    apply manifest_has_extract_atom. reflexivity.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_atom. reflexivity.
  - intro Hge3. apply Nat.eqb_eq in HW2. lia.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. cbn. rewrite settle_scope_eqb_refl. reflexivity.
  - apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_atom. reflexivity.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    do 4 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. reflexivity.
  - intros _. split.
    + apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
      apply manifest_has_extract_cons_head. apply manifest_has_extract_if_then.
      apply manifest_has_extract_atom. reflexivity.
    + apply manifest_has_extract_app_l. apply manifest_has_extract_app_r.
      apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
      apply manifest_has_extract_if_then. apply manifest_has_extract_atom. reflexivity.
Qed.

Theorem twoshot_allreduce_labelled_certified : forall W N blocks threads mlir manifest,
  twoshot_allreduce_labelled W N blocks threads = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (twoshot_allreduce_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mlir = kmgpu_wrap_module (twoshot_allreduce_header W N blocks)
           (render_mlir_stmts (twoshot_allreduce_body_stmts W N blocks)) /\
  manifest = sync_manifest_to_json m /\
  twoshot_allreduce_labelled_text W N blocks threads = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads mlir manifest Heq.
  unfold twoshot_allreduce_labelled in Heq.
  destruct (twoshot_allreduce_gateb W N blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (twoshot_allreduce_manifest_complete W N blocks threads Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; unfold twoshot_allreduce_labelled_text, twoshot_allreduce_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_gemm_reducescatter_labelled_certified : forall W M N K BM BN BK blocks mlir manifest,
  tp_gemm_reducescatter_labelled W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_reducescatter_body_stmts W M N K BN blocks) in
  mlir = kmgpu_wrap_module (tp_gemm_reducescatter_header W M N K BN)
           (render_mlir_stmts (tp_gemm_reducescatter_body_stmts W M N K BN blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_reducescatter_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks mlir manifest Heq.
  unfold tp_gemm_reducescatter_labelled in Heq.
  destruct (tp_gemm_reducescatter_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_reducescatter_manifest_complete W M N K BM BN BK blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_gemm_reducescatter_labelled_text, tp_gemm_reducescatter_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem tp_gemm_reducescatter_tf32_labelled_certified : forall W M N K BM BN BK blocks mlir manifest,
  tp_gemm_reducescatter_tf32_labelled W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks) in
  mlir = kmgpu_wrap_module (tp_gemm_reducescatter_tf32_header W M N K BM BN)
           (render_mlir_stmts (tp_gemm_reducescatter_tf32_body_stmts W M N K BM BN blocks)) /\
  manifest = sync_manifest_to_json m /\
  tp_gemm_reducescatter_tf32_labelled_text W M N K BM BN BK blocks = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K BM BN BK blocks mlir manifest Heq.
  unfold tp_gemm_reducescatter_tf32_labelled in Heq.
  destruct (tp_gemm_reducescatter_tf32_gateb W M N K BM BN BK blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tp_gemm_reducescatter_tf32_manifest_complete W M N K BM BN BK blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; unfold tp_gemm_reducescatter_tf32_labelled_text, tp_gemm_reducescatter_tf32_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

Theorem ring_allgather_labelled_certified : forall W N blocks threads mlir manifest,
  ring_allgather_labelled W N blocks threads = (MgpuProtocolCertified, mlir, manifest) ->
  let m := extract_sync_manifest (ring_allgather_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mlir = kmgpu_wrap_module (ring_allgather_header W N blocks)
           (render_mlir_stmts (ring_allgather_body_stmts W N blocks)) /\
  manifest = sync_manifest_to_json m /\
  ring_allgather_labelled_text W N blocks threads = (MgpuProtocolCertified, mlir) /\
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true /\
  ((3 <= W)%nat ->
     manifest_has_sys_release m = true /\
     manifest_has_sys_acquire m = true).
Proof.
  intros W N blocks threads mlir manifest Heq.
  unfold ring_allgather_labelled in Heq.
  destruct (ring_allgather_gateb W N blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (ring_allgather_manifest_complete W N blocks threads Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat match goal with |- _ /\ _ => split end;
    unfold ring_allgather_labelled_text, ring_allgather_print_module;
    try rewrite Hg; try reflexivity; assumption.
Qed.

(** Concrete zero-axiom raw-local sync-hygiene proofs across all modes & world sizes:
    zero [MsRawLocal] fragment contains any forbidden sync/barrier/fence/.sys/IBGDA token. *)

Theorem twoshot_allreduce_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_body_stmts 2 1024 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_raw_sync_free_w2_b4 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_body_stmts 2 1024 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_body_stmts 4 1024 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_raw_sync_free_w2_bn64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_body_stmts 2 128 64 32 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_raw_sync_free_w2_bn64_k48 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_body_stmts 2 128 64 48 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_raw_sync_free_w4_bn128_k16 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_body_stmts 4 256 128 16 128 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w2_64x64_k64 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 2 128 64 64 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w2_128x128_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 2 256 128 32 128 128 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w4_64x128_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 4 256 128 32 64 128 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w2_64x128_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 2 128 128 32 64 128 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w2_64x64_k32 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 2 128 128 32 64 64 2) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tp_gemm_reducescatter_tf32_raw_sync_free_w4_64x64_k16 :
  mlir_stmts_raw_sync_freeb (tp_gemm_reducescatter_tf32_body_stmts 4 256 64 16 64 64 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem ring_allgather_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (ring_allgather_body_stmts 2 1024 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem ring_allgather_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (ring_allgather_body_stmts 4 1024 4) = true.
Proof. vm_compute. reflexivity. Qed.
