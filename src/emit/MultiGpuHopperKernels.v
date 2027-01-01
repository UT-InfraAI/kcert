(** * Verified Hopper (sm_90a), Multi-Precision (BF16/FP16), Hypercube Tree,
      and MoE All-to-All Multi-GPU Collective MLIR Kernel Emitters
      (Layer 2 — Kcert.Emit)

    Certified MLIR 22 kernel emitters for Phase 6 multi-GPU collectives. Every
    emitter expresses its kernel body as a single [list mlir_stmt] AST
    ([*_body_stmts]), renders MLIR via [render_mlir_stmts], and extracts its
    [sync_manifest_json] directly from that exact same AST via
    [sync_manifest_to_json (extract_sync_manifest ...)] (zero companion shadow
    manifests):
    1. [hopper_tma_twoshot_allreduce_f32_labelled] / [_labelled_text] ->
       [@kcert_hopper_tma_twoshot_allreduce_f32] ([sm_90a], [ClauseTmaAsyncSys])
       Two-Shot P2P-push FP32 AllReduce with explicit Hopper TMA async-proxy
       drain ([cp.async.bulk.commit_group; cp.async.bulk.wait_group 0;
       fence.proxy.async.global;]) before every [.sys] release/acquire sync,
       matching [h100_nvlink_sync_conformance].
    2. [hopper_wgmma_gemm_reducescatter_bf16_labelled] / [_labelled_text] ->
       [@kcert_hopper_wgmma_gemm_reducescatter_bf16] ([sm_90a], BF16)
       Tile-pipelined ([SettleCta], zero whole-GPU [SettleGrid] / [MEMBAR.GPU = 0])
       Hopper [nvvm.wgmma.mma_async] ([m64n64k16], BF16 -> FP32 acc) +
       [fence.proxy.async.shared::cta] + TMA [fence.proxy.async.global] +
       [.sys] release/acquire ReduceScatter in BF16, gated on
       [pipelined_gemm_rs_protocol] and citing [CollectiveMultiPrecBounds.v]
       BF16 envelopes.
    3. [twoshot_allreduce_bf16_labelled] / [_labelled_text] ->
       [@kcert_twoshot_allreduce_bf16] ([sm_80] / [sm_90a], BF16)
       128-bit packed ([vector<4xi32>], 8 BF16/vec) Two-Shot P2P-push AllReduce
       using exact native IEEE RNE BF16 pair addition ([fma.rn.bf16x2] with 1.0,
       zero [.ftz]), matching [CollectiveMultiPrecBounds.bf16_native_allreduce_envelope].
    4. [twoshot_allreduce_f16_labelled] / [_labelled_text] ->
       [@kcert_twoshot_allreduce_f16] ([sm_80] / [sm_90a], FP16)
       128-bit packed ([vector<4xi32>], 8 FP16/vec) Two-Shot P2P-push AllReduce
       using exact native IEEE RNE FP16 pair addition ([add.rn.f16x2], zero [.ftz]),
       explicitly enforcing the [65504] no-overflow guard and metadata from
       [CollectiveMultiPrecBounds.fp16_native_allreduce_envelope] and
       [CollectiveMultiPrecBounds.fmax_f16_eq_65504].
    5. [tree_allreduce_f32_labelled] / [_labelled_text] ->
       [@kcert_tree_allreduce_f32] ([sm_80] / [sm_90a], [W = 2^k], [O(log W)] rounds)
       Recursive-doubling hypercube butterfly AllReduce gated on
       [TreeCollectiveProtocol.tree_allreduce_protocol], emitting [k = log2 W]
       exchange rounds with per-round distinct monotonic epochs and exit tail.
    6. [moe_alltoall_f32_labelled] / [_labelled_text] ->
       [@kcert_moe_alltoall_f32] ([sm_80] / [sm_90a], [2 <= W <= 8])
       Variable-length prefix-sum disjoint [CRemoteWrite] MoE expert-parallel
       All-to-All dispatch/combine kernel gated on
       [MoEAllToAllProtocol.moe_alltoall_protocol].

    Every emitter checks shape/launch preconditions AND executes the decidable
    Layer 1 protocol checker [mgpu_protocol_ok] before emitting MLIR, returning
    [(MgpuRejected, EmptyString)] on failure. All protocol soundness theorems
    are closed under the global context (zero custom axioms, zero [Admitted]).
    Strict Layer 2 ([Kcert.Emit]) compliance. *)

From Stdlib Require Import Lists.List Strings.String Arith.PeanoNat ZArith.ZArith Bool.Bool Lia Reals.Reals Lra.
From Kcert.Spec.machine Require Import ScopedAcquireRelease CollectiveSyncModel.
From Kcert.Spec.target Require Import PtxMultiGpuPremises.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker TwoShotAllReduceProtocol TilePipelinedProtocol
  TreeCollectiveProtocol MoEAllToAllProtocol CollectiveMultiPrecBounds.
From Kcert.Emit Require Import
  NormalizedPrinter GridBarrierPrinter MultiGpuCollectivePrinter CollectiveSyncAtoms MultiGpuKernelEmitter.
Import ListNotations.
Open Scope nat_scope.
Open Scope string_scope.

(** ** 0. Shared Hopper TMA / Packed-BF16 / Packed-FP16 MLIR Emission Helpers *)

(** Exact native IEEE RNE BF16 pair addition ([NormalizedBFloatPairAdd], zero [.ftz]). *)
Definition kmgpu_bf16x2_add_asm : string :=
  "{ .reg .b32 c; mov.b32 c, 0x3f803f80; fma.rn.bf16x2 $0, $1, c, $2; }".

(** Exact native IEEE RNE FP16 pair addition ([NormalizedHalfPairAdd], zero [.ftz]). *)
Definition kmgpu_f16x2_add_asm : string :=
  "add.rn.f16x2 $0, $1, $2;".

(** Emit 128-bit ([vector<4xi32>] = 8 elements) packed BF16 or FP16 vector addition
    using caller-specified lane-index constant prefix [c_pref] (e.g. ["%c"] or ["%v16_c"]). *)
Definition kmgpu_emit_packed16_vec4_add_pref (is_bf16 : bool) (c_pref : string)
    (indent dst_ssa lhs_ssa rhs_ssa tag : string) : string :=
  let asm := if is_bf16 then kmgpu_bf16x2_add_asm else kmgpu_f16x2_add_asm in
  let lane_add (idx : nat) : string :=
    let is := kmgpu_nat idx in
    kmgpu_line indent ("%" ++ tag ++ "_a" ++ is ++ " = llvm.extractelement " ++ lhs_ssa ++ "[" ++ c_pref ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_b" ++ is ++ " = llvm.extractelement " ++ rhs_ssa ++ "[" ++ c_pref ++ is ++ "_i32 : i32] : vector<4xi32>") ++
    kmgpu_line indent ("%" ++ tag ++ "_s" ++ is ++ " = llvm.inline_asm """ ++ asm ++ """, ""=r,r,r"" %" ++ tag ++ "_a" ++ is ++ ", %" ++ tag ++ "_b" ++ is ++ " : (i32, i32) -> i32") in
  lane_add 0 ++ lane_add 1 ++ lane_add 2 ++ lane_add 3 ++
  kmgpu_line indent ("%" ++ tag ++ "_u = llvm.mlir.poison : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v0 = llvm.insertelement %" ++ tag ++ "_s0, %" ++ tag ++ "_u[" ++ c_pref ++ "0_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v1 = llvm.insertelement %" ++ tag ++ "_s1, %" ++ tag ++ "_v0[" ++ c_pref ++ "1_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent ("%" ++ tag ++ "_v2 = llvm.insertelement %" ++ tag ++ "_s2, %" ++ tag ++ "_v1[" ++ c_pref ++ "2_i32 : i32] : vector<4xi32>") ++
  kmgpu_line indent (dst_ssa ++ " = llvm.insertelement %" ++ tag ++ "_s3, %" ++ tag ++ "_v2[" ++ c_pref ++ "3_i32 : i32] : vector<4xi32>").

Definition kmgpu_emit_packed16_vec4_add (is_bf16 : bool)
    (indent dst_ssa lhs_ssa rhs_ssa tag : string) : string :=
  kmgpu_emit_packed16_vec4_add_pref is_bf16 "%c" indent dst_ssa lhs_ssa rhs_ssa tag.

(** Largest finite IEEE 754 binary16 value ([65504], matching [CollectiveMultiPrecBounds.fmax_f16_eq_65504]). *)
Definition fp16_max_finite_Z : Z := 65504%Z.

(** Helper: positive quotient when divisor divides positive dividend. *)
Local Lemma hopper_div_pos_of_mod_zero : forall a b : nat,
  (0 < a -> 0 < b -> a mod b = 0 -> 1 <= a / b)%nat.
Proof.
  intros a b Ha Hb Hmod.
  pose proof (Nat.div_mod a b ltac:(lia)) as Hdm.
  rewrite Hmod in Hdm.
  destruct (a / b)%nat eqn:E; lia.
Qed.

(** ** 1. Kernel 1: Hopper TMA Async-Proxy Two-Shot FP32 AllReduce
          ([@kcert_hopper_tma_twoshot_allreduce_f32], [sm_90a], [ClauseTmaAsyncSys]) *)

Definition hopper_tma_twoshot_allreduce_f32_gateb (W N blocks threads : nat) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? N) && (N mod (W * 4) =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W (fun _ _ => 0)).

(** Hopper [ClauseTmaAsyncSys] sync boundary AST for [W >= 3]:
    async-proxy drain -> intra-GPU settle -> [.sys] release -> [.sys] acquire -> CTA bar.sync. *)
Definition hopper_tma_sync_gen_stmts (W blocks : nat) (is_exit : bool) (tag ep_ssa : string)
    : list mlir_stmt :=
  MsSyncAtom (SaAsyncProxyFence true) :: twoshot_sync_gen_stmts W blocks is_exit tag ep_ssa.

(** Hopper [ClauseTmaAsyncSys] sync boundary AST for [W = 2]:
    async-proxy drain -> intra-GPU settle -> P2P [.sys] release -> local [.sys] acquire -> CTA bar.sync. *)
Definition hopper_tma_sync_w2_stmts (blocks : nat) (is_exit : bool) (ep_ssa : string)
    : list mlir_stmt :=
  MsSyncAtom (SaAsyncProxyFence true) :: twoshot_sync_w2_stmts blocks is_exit ep_ssa.

Definition hopper_tma_twoshot_allreduce_f32_header (W N blocks : nat) : string :=
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_hopper_tma_twoshot_allreduce_f32(" ++
  "%in: memref<" ++ n_s ++ "xf32>, " ++
  "%out: memref<" ++ n_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w2_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition hopper_tma_twoshot_allreduce_f32_body_stmts (W N blocks : nat) : list mlir_stmt :=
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
    kmgpu_l6 "// kcert.target_arch = sm_90a" ++
    kmgpu_l6 "// kcert.sync_clause = ClauseTmaAsyncSys" ++
    kmgpu_l6 "// kcert.protocol = twoshot_push_protocol_with_settle" ++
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
    app
      [MsRawLocal
         (prologue ++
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
          kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>" ++
          kmgpu_l6 "// Phase 0 (Hopper W=2): P2P push of non-owned shard" ++
          kmgpu_l6 "%p0_src = llvm.getelementptr inbounds %in_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
          kmgpu_l6 "%p0_dst = llvm.getelementptr inbounds %other_stg_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
          kmgpu_l6 "scf.for %p0_t = %gid to %cShard_vec step %total_threads {" ++
          kmgpu_l8 "%p0_t64 = arith.index_cast %p0_t : index to i64" ++
          kmgpu_l8 "%p0_tsp = llvm.getelementptr inbounds %p0_src[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
          kmgpu_l8 "%p0_tdp = llvm.getelementptr inbounds %p0_dst[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
          kmgpu_l8 "%p0_tv = llvm.load %p0_tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
          kmgpu_l8 "llvm.store %p0_tv, %p0_tdp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
          kmgpu_l6 "}" ++
          kmgpu_l6 "// Sync 1 (ClauseTmaAsyncSys): TMA drain + settle + .sys release/acquire (ep1)")]
      (app (hopper_tma_sync_w2_stmts blocks false "%ep1")
           (app
              [MsRawLocal
                 (kmgpu_l6 "// Phase 1 (Hopper W=2): local reduce + dual-write to local & peer %out" ++
                  kmgpu_l6 "%p1_in = llvm.getelementptr inbounds %in_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
                  kmgpu_l6 "%p1_stg = llvm.getelementptr inbounds %self_stg_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
                  kmgpu_l6 "%p1_out = llvm.getelementptr inbounds %out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
                  kmgpu_l6 "%p1_pout = llvm.getelementptr inbounds %other_out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
                  kmgpu_l6 "scf.for %p1_t = %gid to %cShard_vec step %total_threads {" ++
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
                  kmgpu_l6 "}" ++
                  kmgpu_l6 "// Sync 2 (ClauseTmaAsyncSys): TMA drain + completion/exit bracket (ep2)")]
              (hopper_tma_sync_w2_stmts blocks true "%ep2")))
  else
    app
      [MsRawLocal
         (prologue ++
          kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg" ++
          kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out" ++
          kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr" ++
          kmgpu_l6 "// Phase 0 (Hopper): Direct NVLink P2P push of non-owned shards (4x ILP)" ++
          twoshot_phase0_gen W shard_vec ++
          kmgpu_l6 "// Sync 1 (ClauseTmaAsyncSys): TMA drain + settle + .sys release/acquire (ep1)")]
      (app (hopper_tma_sync_gen_stmts W blocks false "s1" "%ep1")
           (app
              [MsRawLocal
                 (kmgpu_l6 "// Phase 1 (Hopper): 100% local reduce + dual-write to %out and peers' %out (4x ILP)" ++
                  twoshot_phase1_gen W shard_vec ++
                  kmgpu_l6 "// Sync 2 (ClauseTmaAsyncSys): TMA drain + completion/exit bracket (ep2)")]
              (hopper_tma_sync_gen_stmts W blocks true "s2" "%ep2"))).

Definition hopper_tma_twoshot_allreduce_f32_print_module (W N blocks : nat) : string :=
  kmgpu_wrap_module
    (hopper_tma_twoshot_allreduce_f32_header W N blocks)
    (render_mlir_stmts (hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks)).

Definition hopper_tma_twoshot_allreduce_f32_sync_manifest_json (W N blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks)).

Definition hopper_tma_twoshot_allreduce_f32_labelled (W N blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if hopper_tma_twoshot_allreduce_f32_gateb W N blocks threads then
    let stmts := hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (hopper_tma_twoshot_allreduce_f32_header W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition hopper_tma_twoshot_allreduce_f32_labelled_text (W N blocks threads : nat)
    : mgpu_compile_label * string :=
  if hopper_tma_twoshot_allreduce_f32_gateb W N blocks threads then
    (MgpuProtocolCertified, hopper_tma_twoshot_allreduce_f32_print_module W N blocks)
  else
    (MgpuRejected, "").

(** ** 2. Kernel 2: Hopper WGMMA BF16 Tile-Pipelined GEMM + ReduceScatter
          ([@kcert_hopper_wgmma_gemm_reducescatter_bf16], [sm_90a], BF16)

    Uses 1 warpgroup (128 threads), tile [BM = 64, BN = 64, BK = 16], dynamic SMEM
    (8192 bytes: [As: 64x16 bf16 = 2048B] + [Bs: 16x64 bf16 = 2048B] + staging),
    [fence.proxy.async.shared::cta], [nvvm.wgmma.fence.aligned],
    [nvvm.wgmma.mma_async] ([m64n64k16], BF16 -> FP32 accumulators),
    [nvvm.wgmma.commit.group.sync.aligned], [nvvm.wgmma.wait.group.sync.aligned 0],
    RNE narrowing [cvt.rn.bf16x2.f32], Hopper TMA async drain
    ([cp.async.bulk.commit_group; cp.async.bulk.wait_group 0; fence.proxy.async.global;]),
    per-tile [SettleCta] ([bar.sync 0], ZERO whole-GPU [SettleGrid] -> [MEMBAR.ALL.GPU = 0]),
    and [.sys] release/acquire ReduceScatter with exact BF16 reduction
    (citing [CollectiveMultiPrecBounds.bf16_native_allreduce_envelope] and
    [CollectiveMultiPrecBounds.bf16_fp32_accum_allreduce_envelope]). *)

Definition hopper_wgmma_gemm_reducescatter_bf16_gateb (W M N K blocks : nat) : bool :=
  ((2 <=? W) && (W <=? 8) &&
   (0 <? M) && (0 <? N) && (0 <? K) &&
   (M mod (W * 64) =? 0) && (N mod 64 =? 0) && (K mod 16 =? 0) &&
   (1 <=? blocks))%nat &&
  let T := ((M / 64) * (N / 64))%nat in
  mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W (Nat.min T W) (fun _ _ _ => 0)).

Definition hopper_wgmma_d_struct : string :=
  "!llvm.struct<(" ++ normalized_join ", " (repeat "f32" 32) ++ ")>".

(** Store 32 FP32 WGMMA [m64n64k16] accumulators narrowed via [cvt.rn.bf16x2.f32]
    into a row-major [64 x 64] BF16 tile buffer (2048 [i32] packed pairs, 16
    pairs/thread) using the exact PTX ISA [m64n64k16] accumulator fragment
    coordinate map:
    - [warp = tid / 32], [lane = tid mod 32], [row0 = warp * 16 + lane / 4],
      [col0 = (lane mod 4) * 2];
    - for [g in 0..7]: [d[4*g+0..1]] -> [(row0, g*8 + col0..col0+1)] at pair
      offset [%acc_r0_base + 4*g], and [d[4*g+2..3]] -> [(row0+8, g*8 +
      col0..col0+1)] at pair offset [%acc_r1_base + 4*g]. *)
Definition hopper_wgmma_store_bf16_tile (indent dst_ptr_ssa acc_ssa tag : string) : string :=
  kmgpu_concat
    (map (fun g =>
       let gs := kmgpu_nat g in
       let c_off := kmgpu_nat (4 * g) in
       let d0 := kmgpu_nat (4 * g) in
       let d1 := kmgpu_nat (4 * g + 1) in
       let d2 := kmgpu_nat (4 * g + 2) in
       let d3 := kmgpu_nat (4 * g + 3) in
       let nm := "%" ++ tag ++ "_g" ++ gs in
       kmgpu_line indent (nm ++ "_c = arith.constant " ++ c_off ++ " : i64") ++
       kmgpu_line indent (nm ++ "_lo0 = llvm.extractvalue " ++ acc_ssa ++ "[" ++ d0 ++ "] : " ++ hopper_wgmma_d_struct) ++
       kmgpu_line indent (nm ++ "_hi0 = llvm.extractvalue " ++ acc_ssa ++ "[" ++ d1 ++ "] : " ++ hopper_wgmma_d_struct) ++
       kmgpu_line indent (nm ++ "_pk0 = llvm.inline_asm ""cvt.rn.bf16x2.f32 $0, $1, $2;"", ""=r,f,f"" " ++ nm ++ "_hi0, " ++ nm ++ "_lo0 : (f32, f32) -> i32") ++
       kmgpu_line indent (nm ++ "_off0 = arith.addi %acc_r0_base, " ++ nm ++ "_c : i64") ++
       kmgpu_line indent (nm ++ "_ptr0 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ nm ++ "_off0] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
       kmgpu_line indent ("llvm.store " ++ nm ++ "_pk0, " ++ nm ++ "_ptr0 {alignment = 4 : i64} : i32, !llvm.ptr<1>") ++
       kmgpu_line indent (nm ++ "_lo1 = llvm.extractvalue " ++ acc_ssa ++ "[" ++ d2 ++ "] : " ++ hopper_wgmma_d_struct) ++
       kmgpu_line indent (nm ++ "_hi1 = llvm.extractvalue " ++ acc_ssa ++ "[" ++ d3 ++ "] : " ++ hopper_wgmma_d_struct) ++
       kmgpu_line indent (nm ++ "_pk1 = llvm.inline_asm ""cvt.rn.bf16x2.f32 $0, $1, $2;"", ""=r,f,f"" " ++ nm ++ "_hi1, " ++ nm ++ "_lo1 : (f32, f32) -> i32") ++
       kmgpu_line indent (nm ++ "_off1 = arith.addi %acc_r1_base, " ++ nm ++ "_c : i64") ++
       kmgpu_line indent (nm ++ "_ptr1 = llvm.getelementptr inbounds " ++ dst_ptr_ssa ++ "[" ++ nm ++ "_off1] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
       kmgpu_line indent ("llvm.store " ++ nm ++ "_pk1, " ++ nm ++ "_ptr1 {alignment = 4 : i64} : i32, !llvm.ptr<1>"))
     (seq 0 8)).

(** Transpose-store 8 BF16 elements (one [vector<4xi32>] from row [kk = b_row_t],
    cols [nn = 8 * b_col_t + 0..7] of GMEM [B[K, N]]) into K-major [Bs[N=64, K=16]]
    canonical no-swizzle 8x8 BF16 core-matrix SMEM layout:
    [byte_offset(nn, kk) = (nn / 8) * 256 + (kk / 8) * 128 + (nn mod 8) * 16 + (kk mod 8) * 2]. *)
Definition hopper_wgmma_store_bs_kmajor (indent : string) : string :=
  kmgpu_concat
    (map (fun w =>
       let ws := kmgpu_nat w in
       let lo_off := kmgpu_nat (16 * w) in
       let hi_off := kmgpu_nat (16 * w + 8) in
       kmgpu_line indent ("%bw_" ++ ws ++ " = llvm.extractelement %b_vec[%c" ++ ws ++ "_i32 : i32] : vector<4xi32>") ++
       kmgpu_line indent ("%b_lo_" ++ ws ++ " = llvm.trunc %bw_" ++ ws ++ " : i32 to i16") ++
       kmgpu_line indent ("%b_hi32_" ++ ws ++ " = arith.shrui %bw_" ++ ws ++ ", %c16_i32 : i32") ++
       kmgpu_line indent ("%b_hi_" ++ ws ++ " = llvm.trunc %b_hi32_" ++ ws ++ " : i32 to i16") ++
       kmgpu_line indent ("%b_off_lo_" ++ ws ++ " = arith.constant " ++ lo_off ++ " : i64") ++
       kmgpu_line indent ("%b_p_lo_" ++ ws ++ " = llvm.getelementptr inbounds %Bs_tbase_p[%b_off_lo_" ++ ws ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i16") ++
       kmgpu_line indent ("llvm.store %b_lo_" ++ ws ++ ", %b_p_lo_" ++ ws ++ " {alignment = 2 : i64} : i16, !llvm.ptr<3>") ++
       kmgpu_line indent ("%b_off_hi_" ++ ws ++ " = arith.constant " ++ hi_off ++ " : i64") ++
       kmgpu_line indent ("%b_p_hi_" ++ ws ++ " = llvm.getelementptr inbounds %Bs_tbase_p[%b_off_hi_" ++ ws ++ "] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i16") ++
       kmgpu_line indent ("llvm.store %b_hi_" ++ ws ++ ", %b_p_hi_" ++ ws ++ " {alignment = 2 : i64} : i16, !llvm.ptr<3>"))
     (seq 0 4)).

Definition hopper_wgmma_gemm_reducescatter_bf16_header (W M N K : nat) : string :=
  let w_s := kmgpu_nat W in
  let a_elems := (M * K)%nat in
  let b_elems := (K * N)%nat in
  let c_elems := ((M / W) * N)%nat in
  "gpu.func @kcert_hopper_wgmma_gemm_reducescatter_bf16(" ++
  "%A: memref<" ++ kmgpu_nat a_elems ++ "xbf16>, " ++
  "%B: memref<" ++ kmgpu_nat b_elems ++ "xbf16>, " ++
  "%C_out: memref<" ++ kmgpu_nat c_elems ++ "xbf16>, " ++
  "%peer_stg_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32) kernel".

Definition hopper_wgmma_gemm_reducescatter_bf16_body_stmts (W M N K : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let a_elems := (M * K)%nat in
  let b_elems := (K * N)%nat in
  let c_elems := ((M / W) * N)%nat in
  let tiles_m := (M / 64)%nat in
  let tiles_n := (N / 64)%nat in
  let total_tiles := (tiles_m * tiles_n)%nat in
  let tiles_m_per_rank := (tiles_m / W)%nat in
  let k_steps := (K / 16)%nat in
  let tile_bf16_pairs := 2048%nat in (* 64 * 64 / 2 = 2048 i32 packed bf16x2 words *)
  let tile_v4 := 512%nat in (* 64 * 64 / 8 = 512 vector<4xi32> = 8192 bytes *)
  (* WGMMA SMEM matrix descriptor high bits: no-swizzle canonical 8x8 BF16 core-matrix
     layout with LBO=128B (8<<16), SBO=256B (16<<32), swizzle=0 -> (8<<16)|(16<<32) *)
  let desc_hi_const := "68720001024" in (* (8 << 16) | (16 << 32) *)
  let peer_push_stmts : list mlir_stmt :=
    List.concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         [MsRawLocal
            (kmgpu_l8 ("%own_c_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
             kmgpu_l8 ("%own_eq_" ++ ps ++ " = arith.cmpi eq, %owner_i32, %own_c_" ++ ps ++ " : i32"));
          MsIf ("scf.if %own_eq_" ++ ps)
            [MsRawLocal
               (kmgpu_l10 ("%pdst_base_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%slot_pair_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32") ++
                hopper_wgmma_store_bf16_tile "          " ("%pdst_base_" ++ ps) "%k_res" ("st" ++ ps) ++
                kmgpu_l10 "// Hopper TMA async-proxy global drain + per-tile SettleCta (MEMBAR.GPU = 0)");
             MsSyncAtom (SaAsyncProxyFence true);
             MsSyncAtom (SaGpuSettle SettleCta);
             MsIf "scf.if %is_tid0"
               [MsRawLocal (kmgpu_l12 ("%psig_ch_" ++ ps ++ " = llvm.getelementptr inbounds %sig_ptr_" ++ ps ++ "[%sig_tile_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
                MsSyncAtom (SaSysRelease ("%psig_ch_" ++ ps) "%ep1")] []] []])
       (seq 0 W)) in
  let peer_reduce_stmts : list mlir_stmt :=
    let last_r := "%red_acc_" ++ kmgpu_nat (W - 1) in
    let reduce_steps :=
      kmgpu_concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           let prev := if Nat.eqb p 0 then "%red_zero" else "%red_acc_" ++ kmgpu_nat (p - 1) in
           kmgpu_l12 ("%r_off_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p * tile_v4) ++ " : i64") ++
           kmgpu_l12 ("%r_sbase_" ++ ps ++ " = arith.addi %self_tile_v4_off, %r_off_" ++ ps ++ " : i64") ++
           kmgpu_l12 ("%r_idx_" ++ ps ++ " = arith.addi %r_sbase_" ++ ps ++ ", %rv_i64 : i64") ++
           kmgpu_l12 ("%r_ptr_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%r_idx_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
           kmgpu_l12 ("%r_val_" ++ ps ++ " = llvm.load %r_ptr_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
           (if Nat.eqb p 0 then
              kmgpu_l12 ("%red_acc_0 = arith.ori %r_val_0, %r_val_0 : vector<4xi32>")
            else
              kmgpu_emit_packed16_vec4_add true "            " ("%red_acc_" ++ ps) prev ("%r_val_" ++ ps) ("radd_" ++ ps)))
         (seq 0 W)) in
    let acq_stmts : list mlir_stmt :=
      List.concat
        (map (fun p =>
           let ps := kmgpu_nat p in
           [MsRawLocal
              (kmgpu_l12 ("%acq_off_" ++ ps ++ " = arith.constant " ++ kmgpu_nat (p * 32) ++ " : i64") ++
               kmgpu_l12 ("%acq_tot_" ++ ps ++ " = arith.addi %sig_tile_base, %acq_off_" ++ ps ++ " : i64") ++
               kmgpu_l12 ("%acq_ptr_" ++ ps ++ " = llvm.getelementptr inbounds %self_sig_ptr[%acq_tot_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32"));
            MsSyncAtom (SaSysAcquire ("%acq_ptr_" ++ ps) "%ep1")])
         (seq 0 W)) in
    [MsRawLocal (kmgpu_l8 "%is_owner = arith.cmpi eq, %owner_i32, %rank : i32");
     MsIf "scf.if %is_owner"
       [MsIf "scf.if %is_tid0" acq_stmts [];
        MsSyncAtom (SaGpuSettle SettleCta);
        MsRawLocal
          (kmgpu_l10 "%self_tile_v4_off = arith.muli %t_i64, %cTileStrideV4_i64 : i64" ++
           kmgpu_l10 "scf.for %rv = %tid to %cTileV4 step %c128_idx {" ++
           kmgpu_l12 "%rv_i64 = arith.index_cast %rv : index to i64" ++
           reduce_steps ++
           kmgpu_l12 "%rv_row = arith.divui %rv_i64, %c8_i64 : i64" ++
           kmgpu_l12 "%rv_col_v8 = arith.remui %rv_i64, %c8_i64 : i64" ++
           kmgpu_l12 "%out_row = arith.addi %out_row0, %rv_row : i64" ++
           kmgpu_l12 "%out_row_v8 = arith.muli %out_row, %cN_v8_i64 : i64" ++
           kmgpu_l12 "%out_col_v8 = arith.addi %col0_v8, %rv_col_v8 : i64" ++
           kmgpu_l12 "%out_v4_idx = arith.addi %out_row_v8, %out_col_v8 : i64" ++
           kmgpu_l12 "%out_v4_ptr = llvm.getelementptr inbounds %C_ptr[%out_v4_idx] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
           kmgpu_l12 ("llvm.store " ++ last_r ++ ", %out_v4_ptr {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
           kmgpu_l10 "}" ++
           kmgpu_l10 "// Per-tile exit bracket release (grs_exit_tail / %ep2, SettleCta, MEMBAR.ALL.GPU = 0)");
        MsSyncAtom (SaGpuSettle SettleCta);
        MsIf "scf.if %is_tid0"
          [MsRawLocal
             (kmgpu_l12 "%exit_t_off = arith.muli %t_i64, %c32_i64 : i64" ++
              kmgpu_l12 "%exit_sig_off = arith.addi %cExitSigBase_i64, %exit_t_off : i64" ++
              kmgpu_l12 "%self_exit_sig = llvm.getelementptr inbounds %self_sig_ptr[%exit_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
           MsSyncAtom (SaExitRelease "%self_exit_sig" "%ep2")] []] []] in
  let prologue :=
    kmgpu_l6 "// kcert.target_arch = sm_90a" ++
    kmgpu_l6 "// kcert.sync_clause = ClauseTmaAsyncSys" ++
    kmgpu_l6 "// kcert.protocol = pipelined_gemm_rs_protocol" ++
    kmgpu_l6 "// kcert.numerical_contract = CollectiveMultiPrecBounds.bf16_fp32_accum_allreduce_envelope" ++
    kmgpu_l6 "// kcert.dynamic_smem_bytes = 8192" ++
    kmgpu_l6 "%kdyn_raw = gpu.dynamic_shared_memory : memref<?xi8, #gpu.address_space<workgroup>>" ++
    kmgpu_l6 "%kdyn_ix = memref.extract_aligned_pointer_as_index %kdyn_raw : memref<?xi8, #gpu.address_space<workgroup>> -> index" ++
    kmgpu_l6 "%kdyn_q = arith.index_cast %kdyn_ix : index to i64" ++
    kmgpu_l6 "%As_ptr = llvm.inttoptr %kdyn_q : i64 to !llvm.ptr<3>" ++
    kmgpu_l6 "%c2048_i64 = arith.constant 2048 : i64" ++
    kmgpu_l6 "%Bs_q = arith.addi %kdyn_q, %c2048_i64 : i64" ++
    kmgpu_l6 "%Bs_ptr = llvm.inttoptr %Bs_q : i64 to !llvm.ptr<3>" ++
    (* Canonical 64-bit WGMMA descriptors for As and Bs *)
    kmgpu_l6 "%cSmemMask = arith.constant 262143 : i64" ++
    kmgpu_l6 "%c4_i64 = arith.constant 4 : i64" ++
    kmgpu_l6 ("%cDescHi = arith.constant " ++ desc_hi_const ++ " : i64") ++
    kmgpu_l6 "%As_lo = arith.andi %kdyn_q, %cSmemMask : i64" ++
    kmgpu_l6 "%As_sh = arith.shrui %As_lo, %c4_i64 : i64" ++
    kmgpu_l6 "%desc_a = arith.ori %As_sh, %cDescHi : i64" ++
    kmgpu_l6 "%Bs_lo = arith.andi %Bs_q, %cSmemMask : i64" ++
    kmgpu_l6 "%Bs_sh = arith.shrui %Bs_lo, %c4_i64 : i64" ++
    kmgpu_l6 "%desc_b = arith.ori %Bs_sh, %cDescHi : i64" ++
    (* Thread & grid geometry *)
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%tid_i64 = arith.index_cast %tid : index to i64" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 "%c1_idx = arith.constant 1 : index" ++
    kmgpu_l6 "%c128_idx = arith.constant 128 : index" ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%c16_i32 = arith.constant 16 : i32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 ("%cTotalTiles = arith.constant " ++ kmgpu_nat total_tiles ++ " : index") ++
    kmgpu_l6 ("%cTilesN = arith.constant " ++ kmgpu_nat tiles_n ++ " : index") ++
    kmgpu_l6 ("%cTilesMPerRank = arith.constant " ++ kmgpu_nat tiles_m_per_rank ++ " : index") ++
    kmgpu_l6 ("%cKSteps = arith.constant " ++ kmgpu_nat k_steps ++ " : index") ++
    kmgpu_l6 ("%cK_v8_i64 = arith.constant " ++ kmgpu_nat (K / 8) ++ " : i64") ++
    kmgpu_l6 ("%cN_v8_i64 = arith.constant " ++ kmgpu_nat (N / 8) ++ " : i64") ++
    kmgpu_l6 "%c64_i64 = arith.constant 64 : i64" ++
    kmgpu_l6 "%c16_i64 = arith.constant 16 : i64" ++
    kmgpu_l6 "%c2_i64 = arith.constant 2 : i64" ++
    kmgpu_l6 "%c8_i64 = arith.constant 8 : i64" ++
    kmgpu_l6 "%c32_i64 = arith.constant 32 : i64" ++
    kmgpu_l6 "%c128_i64 = arith.constant 128 : i64" ++
    kmgpu_l6 "%c256_i64 = arith.constant 256 : i64" ++
    kmgpu_l6 ("%cTilePairs_i64 = arith.constant " ++ kmgpu_nat tile_bf16_pairs ++ " : i64") ++
    kmgpu_l6 ("%cTileStridePairs_i64 = arith.constant " ++ kmgpu_nat (W * tile_bf16_pairs) ++ " : i64") ++
    kmgpu_l6 ("%cTileV4 = arith.constant " ++ kmgpu_nat tile_v4 ++ " : index") ++
    kmgpu_l6 ("%cTileStrideV4_i64 = arith.constant " ++ kmgpu_nat (W * tile_v4) ++ " : i64") ++
    kmgpu_l6 ("%cSigTileStride_i64 = arith.constant " ++ kmgpu_nat (W * 32) ++ " : i64") ++
    kmgpu_l6 ("%cExitSigBase_i64 = arith.constant " ++ kmgpu_nat (total_tiles * W * 32) ++ " : i64") ++
    (* Global pointers *)
    kmgpu_l6 ("%A_i = memref.extract_aligned_pointer_as_index %A : memref<" ++ kmgpu_nat a_elems ++ "xbf16> -> index") ++
    kmgpu_l6 "%A_q = arith.index_cast %A_i : index to i64" ++
    kmgpu_l6 "%A_ptr = llvm.inttoptr %A_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%B_i = memref.extract_aligned_pointer_as_index %B : memref<" ++ kmgpu_nat b_elems ++ "xbf16> -> index") ++
    kmgpu_l6 "%B_q = arith.index_cast %B_i : index to i64" ++
    kmgpu_l6 "%B_ptr = llvm.inttoptr %B_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%C_i = memref.extract_aligned_pointer_as_index %C_out : memref<" ++ kmgpu_nat c_elems ++ "xbf16> -> index") ++
    kmgpu_l6 "%C_q = arith.index_cast %C_i : index to i64" ++
    kmgpu_l6 "%C_ptr = llvm.inttoptr %C_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_stg_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_stg_bufs" "peer_stg" ++
    kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr" ++
    (* WGMMA m64n64k16 accumulator fragment base pair offsets in row-major 64x64 BF16 tile *)
    kmgpu_l6 "%acc_warp = arith.divui %tid_i64, %c32_i64 : i64" ++
    kmgpu_l6 "%acc_lane = arith.remui %tid_i64, %c32_i64 : i64" ++
    kmgpu_l6 "%acc_w16 = arith.muli %acc_warp, %c16_i64 : i64" ++
    kmgpu_l6 "%acc_l4 = arith.divui %acc_lane, %c4_i64 : i64" ++
    kmgpu_l6 "%acc_row0 = arith.addi %acc_w16, %acc_l4 : i64" ++
    kmgpu_l6 "%acc_col0_p = arith.remui %acc_lane, %c4_i64 : i64" ++
    kmgpu_l6 "%acc_r0_mul = arith.muli %acc_row0, %c32_i64 : i64" ++
    kmgpu_l6 "%acc_r0_base = arith.addi %acc_r0_mul, %acc_col0_p : i64" ++
    kmgpu_l6 "%acc_r1_base = arith.addi %acc_r0_base, %c256_i64 : i64" ++
    (* Thread-to-SMEM canonical no-swizzle 8x8 BF16 core-matrix coordinates *)
    kmgpu_l6 "%a_row_t = arith.divui %tid_i64, %c2_i64 : i64" ++
    kmgpu_l6 "%a_col_t = arith.remui %tid_i64, %c2_i64 : i64" ++
    kmgpu_l6 "%a_rblk = arith.divui %a_row_t, %c8_i64 : i64" ++
    kmgpu_l6 "%a_rsub = arith.remui %a_row_t, %c8_i64 : i64" ++
    kmgpu_l6 "%a_s_t0 = arith.muli %a_rblk, %c16_i64 : i64" ++
    kmgpu_l6 "%a_s_t1 = arith.muli %a_col_t, %c8_i64 : i64" ++
    kmgpu_l6 "%a_s_t2 = arith.addi %a_s_t0, %a_s_t1 : i64" ++
    kmgpu_l6 "%a_smem_v8 = arith.addi %a_s_t2, %a_rsub : i64" ++
    kmgpu_l6 "%As_ld_p = llvm.getelementptr inbounds %As_ptr[%a_smem_v8] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, vector<4xi32>" ++
    kmgpu_l6 "%b_row_t = arith.divui %tid_i64, %c8_i64 : i64" ++
    kmgpu_l6 "%b_col_t = arith.remui %tid_i64, %c8_i64 : i64" ++
    kmgpu_l6 "%b_kblk = arith.divui %b_row_t, %c8_i64 : i64" ++
    kmgpu_l6 "%b_ksub = arith.remui %b_row_t, %c8_i64 : i64" ++
    kmgpu_l6 "%b_s_t0 = arith.muli %b_col_t, %c128_i64 : i64" ++
    kmgpu_l6 "%b_s_t1 = arith.muli %b_kblk, %c64_i64 : i64" ++
    kmgpu_l6 "%b_s_t2 = arith.addi %b_s_t0, %b_s_t1 : i64" ++
    kmgpu_l6 "%b_smem_base = arith.addi %b_s_t2, %b_ksub : i64" ++
    kmgpu_l6 "%Bs_tbase_p = llvm.getelementptr inbounds %Bs_ptr[%b_smem_base] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i16" ++
    kmgpu_l6 ("%zero_acc = llvm.mlir.zero : " ++ hopper_wgmma_d_struct) in
  [MsRawLocal prologue;
   MsFor "scf.for %t = %bid to %cTotalTiles step %gdim"
     (app
        [MsRawLocal
           (kmgpu_l8 "%tm = arith.divui %t, %cTilesN : index" ++
            kmgpu_l8 "%tn = arith.remui %t, %cTilesN : index" ++
            kmgpu_l8 "%owner_idx = arith.divui %tm, %cTilesMPerRank : index" ++
            kmgpu_l8 "%local_tm = arith.remui %tm, %cTilesMPerRank : index" ++
            kmgpu_l8 "%local_tm_i64 = arith.index_cast %local_tm : index to i64" ++
            kmgpu_l8 "%out_row0 = arith.muli %local_tm_i64, %c64_i64 : i64" ++
            kmgpu_l8 "%owner_i32 = arith.index_cast %owner_idx : index to i32" ++
            kmgpu_l8 "%t_i64 = arith.index_cast %t : index to i64" ++
            kmgpu_l8 "%tm_i64 = arith.index_cast %tm : index to i64" ++
            kmgpu_l8 "%tn_i64 = arith.index_cast %tn : index to i64" ++
            kmgpu_l8 "%row0 = arith.muli %tm_i64, %c64_i64 : i64" ++
            kmgpu_l8 "%col0_v8 = arith.muli %tn_i64, %c8_i64 : i64" ++
            kmgpu_l8 "%a_gr = arith.addi %row0, %a_row_t : i64" ++
            kmgpu_l8 "%a_gr_v8 = arith.muli %a_gr, %cK_v8_i64 : i64" ++
            kmgpu_l8 "%a_gbase = arith.addi %a_gr_v8, %a_col_t : i64" ++
            kmgpu_l8 "%b_gc_v8 = arith.addi %col0_v8, %b_col_t : i64");
         MsFor
           ("%k_res = scf.for %ks = %c0_idx to %cKSteps step %c1_idx iter_args(%acc = %zero_acc) -> (" ++ hopper_wgmma_d_struct ++ ")")
           [MsRawLocal
              (kmgpu_l10 "%ks_i64 = arith.index_cast %ks : index to i64" ++
               kmgpu_l10 "%k_v8 = arith.muli %ks_i64, %c2_i64 : i64" ++
               kmgpu_l10 "%a_gi = arith.addi %a_gbase, %k_v8 : i64" ++
               kmgpu_l10 "%a_gp = llvm.getelementptr inbounds %A_ptr[%a_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
               kmgpu_l10 "%a_vec = llvm.load %a_gp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
               kmgpu_l10 "llvm.store %a_vec, %As_ld_p {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<3>" ++
               kmgpu_l10 "%k_row = arith.muli %ks_i64, %c16_i64 : i64" ++
               kmgpu_l10 "%b_gr = arith.addi %k_row, %b_row_t : i64" ++
               kmgpu_l10 "%b_gr_v8 = arith.muli %b_gr, %cN_v8_i64 : i64" ++
               kmgpu_l10 "%b_gi = arith.addi %b_gr_v8, %b_gc_v8 : i64" ++
               kmgpu_l10 "%b_gp = llvm.getelementptr inbounds %B_ptr[%b_gi] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
               kmgpu_l10 "%b_vec = llvm.load %b_gp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
               hopper_wgmma_store_bs_kmajor "          ");
            MsSyncAtom SaAsyncProxyFenceShared;
            MsSyncAtom (SaGpuSettle SettleCta);
            MsRawLocal
              (kmgpu_l10 "nvvm.wgmma.fence.aligned" ++
               kmgpu_l10 ("%acc_next = nvvm.wgmma.mma_async %desc_a, %desc_b, %acc, #nvvm.shape<m = 64, n = 64, k = 16>, D [<f32>, #nvvm.wgmma_scale_out<one>], A [<bf16>, #nvvm.wgmma_scale_in<one>, <row>], B [<bf16>, #nvvm.wgmma_scale_in<one>, <col>] : " ++ hopper_wgmma_d_struct ++ " -> " ++ hopper_wgmma_d_struct) ++
               kmgpu_l10 "nvvm.wgmma.commit.group.sync.aligned" ++
               kmgpu_l10 "nvvm.wgmma.wait.group.sync.aligned 0");
            MsSyncAtom (SaGpuSettle SettleCta);
            MsRawLocal (kmgpu_l10 ("scf.yield %acc_next : " ++ hopper_wgmma_d_struct))];
         MsRawLocal
           (kmgpu_l8 "%slot_t_base = arith.muli %t_i64, %cTileStridePairs_i64 : i64" ++
            kmgpu_l8 "%rank_pair_off = arith.muli %rank_i64, %cTilePairs_i64 : i64" ++
            kmgpu_l8 "%slot_pair_off = arith.addi %slot_t_base, %rank_pair_off : i64" ++
            kmgpu_l8 "%sig_tile_base = arith.muli %t_i64, %cSigTileStride_i64 : i64" ++
            kmgpu_l8 "%sig_rank_off = arith.muli %rank_i64, %c32_i64 : i64" ++
            kmgpu_l8 "%sig_tile_off = arith.addi %sig_tile_base, %sig_rank_off : i64")]
        (app peer_push_stmts peer_reduce_stmts));
   MsRawLocal
     (kmgpu_l6 "// Cross-launch exit bracket epilogue (grs_exit_tail / %ep2, SettleCta, MEMBAR.ALL.GPU = 0)");
   MsFor "scf.for %et = %bid to %cTotalTiles step %gdim"
     [MsRawLocal
        (kmgpu_l8 "%etm = arith.divui %et, %cTilesN : index" ++
         kmgpu_l8 "%eowner_idx = arith.divui %etm, %cTilesMPerRank : index" ++
         kmgpu_l8 "%eowner_i32 = arith.index_cast %eowner_idx : index to i32" ++
         kmgpu_l8 "%enot_owner = arith.cmpi ne, %eowner_i32, %rank : i32" ++
         kmgpu_l8 "%edo_wait = arith.andi %enot_owner, %is_tid0 : i1");
      MsIf "scf.if %edo_wait"
        [MsRawLocal
           (kmgpu_l10 "%et_i64 = arith.index_cast %et : index to i64" ++
            kmgpu_l10 "%et_off = arith.muli %et_i64, %c32_i64 : i64" ++
            kmgpu_l10 "%e_sig_off = arith.addi %cExitSigBase_i64, %et_off : i64" ++
            kmgpu_l10 ("%eowner_sig_raw = memref.load %sig_bufs[%eowner_idx] : memref<" ++ w_s ++ "xi64>") ++
            kmgpu_l10 "%eowner_sig_ptr = llvm.inttoptr %eowner_sig_raw : i64 to !llvm.ptr<1>" ++
            kmgpu_l10 "%e_sig_ptr = llvm.getelementptr inbounds %eowner_sig_ptr[%e_sig_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, i32");
         MsSyncAtom (SaExitAcquire "%e_sig_ptr" "%ep2")] [];
      MsSyncAtom (SaGpuSettle SettleCta)]].

Definition hopper_wgmma_gemm_reducescatter_bf16_print_module (W M N K : nat) : string :=
  kmgpu_wrap_module
    (hopper_wgmma_gemm_reducescatter_bf16_header W M N K)
    (render_mlir_stmts (hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K)).

Definition hopper_wgmma_gemm_reducescatter_bf16_sync_manifest_json (W M N K : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K)).

Definition hopper_wgmma_gemm_reducescatter_bf16_labelled (W M N K blocks : nat)
    : mgpu_compile_label * string * string :=
  if hopper_wgmma_gemm_reducescatter_bf16_gateb W M N K blocks then
    let stmts := hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (hopper_wgmma_gemm_reducescatter_bf16_header W M N K) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition hopper_wgmma_gemm_reducescatter_bf16_labelled_text (W M N K blocks : nat)
    : mgpu_compile_label * string :=
  if hopper_wgmma_gemm_reducescatter_bf16_gateb W M N K blocks then
    (MgpuProtocolCertified, hopper_wgmma_gemm_reducescatter_bf16_print_module W M N K)
  else
    (MgpuRejected, "").

(** ** 3. Kernels 3 & 4: Packed 128-bit BF16 and FP16 Two-Shot NVLink AllReduce
          ([@kcert_twoshot_allreduce_bf16], [@kcert_twoshot_allreduce_f16],
           [sm_80] & [sm_90a]) *)

Definition twoshot_allreduce_bf16_gateb (W N blocks threads : nat) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? N) && (N mod (W * 8) =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W (fun _ _ => 0)).

(** FP16 Two-Shot AllReduce gate explicitly enforces the exact integer inequality
    implying [CollectiveMultiPrecBounds.fp16_native_allreduce_envelope]'s strict
    [65504] no-overflow hypothesis (including [gamma_f16 (W - 1)] rounding growth
    and [eta_f16] subnormal floor):
    [(2048 * max_abs_sum < (2048 - (W - 1)) * 65504 - 1)%Z]. *)
Definition twoshot_allreduce_f16_gateb (W N blocks threads : nat) (max_abs_sum : Z) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? N) && (N mod (W * 8) =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  ((0 <=? max_abs_sum) &&
   (2048 * max_abs_sum <? (2048 - Z.of_nat (W - 1)) * fp16_max_finite_Z - 1))%Z &&
  let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W (fun _ _ => 0)).

Definition twoshot_packed16_phase0_gen (W shard_vec : nat) : string :=
  kmgpu_concat
    (map (fun p =>
       let ps := kmgpu_nat p in
       let src_off_s := kmgpu_nat (p * shard_vec) in
       kmgpu_l6 ("%p0_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
       kmgpu_l6 ("%p0_ne_" ++ ps ++ " = arith.cmpi ne, %p0_cp_" ++ ps ++ ", %rank : i32") ++
       kmgpu_l6 ("scf.if %p0_ne_" ++ ps ++ " {") ++
       kmgpu_l8 ("%p0_soff_" ++ ps ++ " = arith.constant " ++ src_off_s ++ " : i64") ++
       kmgpu_l8 ("%p0_sbase_" ++ ps ++ " = llvm.getelementptr inbounds %in_ptr[%p0_soff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
       kmgpu_l8 ("%p0_dbase_" ++ ps ++ " = llvm.getelementptr inbounds %peer_stg_" ++ ps ++ "[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
       kmgpu_l8 ("scf.for %p0_t_" ++ ps ++ " = %gid to %cShard_vec step %total_threads {") ++
       kmgpu_l10 ("%p0_t64_" ++ ps ++ " = arith.index_cast %p0_t_" ++ ps ++ " : index to i64") ++
       kmgpu_l10 ("%p0_tsp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_sbase_" ++ ps ++ "[%p0_t64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
       kmgpu_l10 ("%p0_tdp_" ++ ps ++ " = llvm.getelementptr inbounds %p0_dbase_" ++ ps ++ "[%p0_t64_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
       kmgpu_l10 ("%p0_tv_" ++ ps ++ " = llvm.load %p0_tsp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
       kmgpu_l10 ("llvm.store %p0_tv_" ++ ps ++ ", %p0_tdp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
       kmgpu_l8 "}" ++
       kmgpu_l6 "}")
     (seq 0 W)).

Definition twoshot_packed16_phase1_gen (is_bf16 : bool) (W shard_vec : nat) : string :=
  let pre_ptrs :=
    kmgpu_l6 "%p1_in_base = llvm.getelementptr inbounds %in_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
    kmgpu_l6 "%p1_out_base = llvm.getelementptr inbounds %out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let off_s := kmgpu_nat (p * shard_vec) in
         kmgpu_l6 ("%p1_stgoff_" ++ ps ++ " = arith.constant " ++ off_s ++ " : i64") ++
         kmgpu_l6 ("%p1_stgbase_" ++ ps ++ " = llvm.getelementptr inbounds %self_stg_ptr[%p1_stgoff_" ++ ps ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_l6 ("%p1_poutbase_" ++ ps ++ " = llvm.getelementptr inbounds %peer_out_" ++ ps ++ "[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>"))
       (seq 0 W)) in
  let last_t := "%t_acc_" ++ kmgpu_nat (W - 1) in
  let reduce_peers :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         let prev := if Nat.eqb p 0 then "%t_in0" else "%t_acc_" ++ kmgpu_nat (p - 1) in
         kmgpu_l8 ("%t_cp_" ++ ps ++ " = arith.constant " ++ ps ++ " : i32") ++
         kmgpu_l8 ("%t_ne_" ++ ps ++ " = arith.cmpi ne, %t_cp_" ++ ps ++ ", %rank : i32") ++
         kmgpu_l8 ("%t_acc_" ++ ps ++ " = scf.if %t_ne_" ++ ps ++ " -> (vector<4xi32>) {") ++
         kmgpu_l10 ("%t_sp_" ++ ps ++ " = llvm.getelementptr inbounds %p1_stgbase_" ++ ps ++ "[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_l10 ("%t_v_" ++ ps ++ " = llvm.load %t_sp_" ++ ps ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>") ++
         kmgpu_emit_packed16_vec4_add is_bf16 "          " ("%t_a_" ++ ps) prev ("%t_v_" ++ ps) ("ta" ++ ps) ++
         kmgpu_l10 ("scf.yield %t_a_" ++ ps ++ " : vector<4xi32>") ++
         kmgpu_l8 "} else {" ++
         kmgpu_l10 ("scf.yield " ++ prev ++ " : vector<4xi32>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  let push_peers :=
    kmgpu_concat
      (map (fun p =>
         let ps := kmgpu_nat p in
         kmgpu_l8 ("scf.if %t_ne_" ++ ps ++ " {") ++
         kmgpu_l10 ("%t_pp_" ++ ps ++ " = llvm.getelementptr inbounds %p1_poutbase_" ++ ps ++ "[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>") ++
         kmgpu_l10 ("llvm.store " ++ last_t ++ ", %t_pp_" ++ ps ++ " {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
         kmgpu_l8 "}")
       (seq 0 W)) in
  pre_ptrs ++
  kmgpu_l6 "scf.for %t_iv = %gid to %cShard_vec step %total_threads {" ++
  kmgpu_l8 "%t_i64 = arith.index_cast %t_iv : index to i64" ++
  kmgpu_l8 "%t_ip = llvm.getelementptr inbounds %p1_in_base[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
  kmgpu_l8 "%t_in0 = llvm.load %t_ip {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
  reduce_peers ++
  kmgpu_l8 "%t_op = llvm.getelementptr inbounds %p1_out_base[%t_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
  kmgpu_l8 ("llvm.store " ++ last_t ++ ", %t_op {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>") ++
  push_peers ++
  kmgpu_l6 "}".

Definition twoshot_allreduce_packed16_header (is_bf16 : bool) (W N blocks : nat) : string :=
  let elem_ty := if is_bf16 then "bf16" else "f16" in
  let fn_name := if is_bf16 then "@kcert_twoshot_allreduce_bf16" else "@kcert_twoshot_allreduce_f16" in
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func " ++ fn_name ++ "(" ++
  "%in: memref<" ++ n_s ++ "x" ++ elem_ty ++ ">, " ++
  "%out: memref<" ++ n_s ++ "x" ++ elem_ty ++ ">, " ++
  "%peer_bufs: memref<" ++ w2_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition twoshot_allreduce_packed16_body_stmts
    (is_bf16 : bool) (W N blocks : nat) (max_abs_sum : Z) : list mlir_stmt :=
  let elem_ty := if is_bf16 then "bf16" else "f16" in
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let w2_s := kmgpu_nat (2 * W) in
  let shard_vec := (N / (W * 8))%nat in
  let shard_vec_s := kmgpu_nat shard_vec in
  let is_single := Nat.eqb blocks 1 in
  let is_w2 := Nat.eqb W 2 in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let prec_metadata :=
    if is_bf16 then
      kmgpu_l6 "// kcert.numerical_contract = CollectiveMultiPrecBounds.bf16_native_allreduce_envelope" ++
      kmgpu_l6 "// kcert.precision_format = bf16"
    else
      kmgpu_l6 "// kcert.numerical_contract = CollectiveMultiPrecBounds.fp16_native_allreduce_envelope" ++
      kmgpu_l6 "// kcert.precision_format = f16" ++
      kmgpu_l6 ("// kcert.fp16_max_finite = " ++ normalized_decimal fp16_max_finite_Z) ++
      kmgpu_l6 ("// kcert.fp16_declared_abs_sum_bound = " ++ normalized_decimal max_abs_sum) ++
      kmgpu_l6 "// kcert.fp16_no_overflow_guard = (1 + gamma_f16(W-1))*S + ((W-1)/(1-(W-1)*u_f16))*eta_f16 < 65504" in
  let prologue :=
    prec_metadata ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%bdim = gpu.block_dim  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
    kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
    kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 ("%cShard_vec = arith.constant " ++ shard_vec_s ++ " : index") ++
    kmgpu_l6 ("%cShard_vec_i64 = arith.constant " ++ shard_vec_s ++ " : i64") ++
    kmgpu_l6 "%c0_i32 = arith.constant 0 : i32" ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%c2_i32 = arith.constant 2 : i32" ++
    kmgpu_l6 "%c3_i32 = arith.constant 3 : i32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%ep2 = arith.addi %epoch_base, %c2_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kmgpu_l6 "%rank_i64 = arith.extui %rank : i32 to i64" ++
    kmgpu_l6 "%rank_shard_off = arith.muli %rank_i64, %cShard_vec_i64 : i64" ++
    kgrid_extract ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ n_s ++ "x" ++ elem_ty ++ "> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ n_s ++ "x" ++ elem_ty ++ "> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w2_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" in
  if is_w2 then
    app
      [MsRawLocal
         (prologue ++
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
          kmgpu_l6 "%other_sig_ptr = llvm.inttoptr %other_sig_raw : i64 to !llvm.ptr<1>" ++
          kmgpu_l6 "// Phase 0 (W=2 packed 128-bit): direct NVLink P2P push of non-owned shard" ++
          kmgpu_l6 "%p0_src = llvm.getelementptr inbounds %in_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
          kmgpu_l6 "%p0_dst = llvm.getelementptr inbounds %other_stg_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
          kmgpu_l6 "scf.for %p0_t = %gid to %cShard_vec step %total_threads {" ++
          kmgpu_l8 "%p0_t64 = arith.index_cast %p0_t : index to i64" ++
          kmgpu_l8 "%p0_tsp = llvm.getelementptr inbounds %p0_src[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
          kmgpu_l8 "%p0_tdp = llvm.getelementptr inbounds %p0_dst[%p0_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
          kmgpu_l8 "%p0_tv = llvm.load %p0_tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
          kmgpu_l8 "llvm.store %p0_tv, %p0_tdp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>" ++
          kmgpu_l6 "}" ++
          kmgpu_l6 "// Sync 1: Settle + .sys release/acquire (ep1)")]
      (app (twoshot_sync_w2_stmts blocks false "%ep1")
           (app
              [MsRawLocal
                 (kmgpu_l6 "// Phase 1 (W=2 packed 128-bit): exact local reduce + dual-write to local & peer %out" ++
                  kmgpu_l6 "%p1_in = llvm.getelementptr inbounds %in_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l6 "%p1_stg = llvm.getelementptr inbounds %self_stg_ptr[%other_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l6 "%p1_out = llvm.getelementptr inbounds %out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l6 "%p1_pout = llvm.getelementptr inbounds %other_out_ptr[%rank_shard_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l6 "scf.for %p1_t = %gid to %cShard_vec step %total_threads {" ++
                  kmgpu_l8 "%p1_t64 = arith.index_cast %p1_t : index to i64" ++
                  kmgpu_l8 "%p1_tip = llvm.getelementptr inbounds %p1_in[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l8 "%p1_tsp = llvm.getelementptr inbounds %p1_stg[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l8 "%p1_ta = llvm.load %p1_tip {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
                  kmgpu_l8 "%p1_tb = llvm.load %p1_tsp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xi32>" ++
                  kmgpu_emit_packed16_vec4_add is_bf16 "        " "%p1_ts" "%p1_ta" "%p1_tb" "w2add" ++
                  kmgpu_l8 "%p1_top = llvm.getelementptr inbounds %p1_out[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l8 "%p1_tpp = llvm.getelementptr inbounds %p1_pout[%p1_t64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xi32>" ++
                  kmgpu_l8 "llvm.store %p1_ts, %p1_top {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>" ++
                  kmgpu_l8 "llvm.store %p1_ts, %p1_tpp {alignment = 16 : i64} : vector<4xi32>, !llvm.ptr<1>" ++
                  kmgpu_l6 "}" ++
                  kmgpu_l6 "// Sync 2: Completion + Exit bracket combined (ep2)")]
              (twoshot_sync_w2_stmts blocks true "%ep2")))
  else
    app
      [MsRawLocal
         (prologue ++
          kmgpu_preload_ptrs_off (2 * W) 0 W "%peer_bufs" "peer_stg" ++
          kmgpu_preload_ptrs_off (2 * W) W W "%peer_bufs" "peer_out" ++
          kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr" ++
          kmgpu_l6 "// Phase 0 (packed 128-bit): Direct NVLink P2P push of non-owned shards" ++
          twoshot_packed16_phase0_gen W shard_vec ++
          kmgpu_l6 "// Sync 1: Settle + .sys release/acquire (ep1)")]
      (app (twoshot_sync_gen_stmts W blocks false "s1" "%ep1")
           (app
              [MsRawLocal
                 (kmgpu_l6 "// Phase 1 (packed 128-bit): local reduce + dual-write to %out and peers' %out" ++
                  twoshot_packed16_phase1_gen is_bf16 W shard_vec ++
                  kmgpu_l6 "// Sync 2: Completion + Exit bracket combined (ep2)")]
              (twoshot_sync_gen_stmts W blocks true "s2" "%ep2"))).

Definition twoshot_allreduce_packed16_print_module
    (is_bf16 : bool) (W N blocks : nat) (max_abs_sum : Z) : string :=
  kmgpu_wrap_module
    (twoshot_allreduce_packed16_header is_bf16 W N blocks)
    (render_mlir_stmts (twoshot_allreduce_packed16_body_stmts is_bf16 W N blocks max_abs_sum)).

Definition twoshot_allreduce_bf16_body_stmts (W N blocks : nat) : list mlir_stmt :=
  twoshot_allreduce_packed16_body_stmts true W N blocks 0%Z.

Definition twoshot_allreduce_bf16_sync_manifest_json (W N blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (twoshot_allreduce_bf16_body_stmts W N blocks)).

Definition twoshot_allreduce_bf16_labelled (W N blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if twoshot_allreduce_bf16_gateb W N blocks threads then
    let stmts := twoshot_allreduce_bf16_body_stmts W N blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (twoshot_allreduce_packed16_header true W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition twoshot_allreduce_bf16_labelled_text (W N blocks threads : nat)
    : mgpu_compile_label * string :=
  if twoshot_allreduce_bf16_gateb W N blocks threads then
    (MgpuProtocolCertified, twoshot_allreduce_packed16_print_module true W N blocks 0%Z)
  else
    (MgpuRejected, "").

Definition twoshot_allreduce_f16_body_stmts (W N blocks : nat) (max_abs_sum : Z) : list mlir_stmt :=
  twoshot_allreduce_packed16_body_stmts false W N blocks max_abs_sum.

Definition twoshot_allreduce_f16_sync_manifest_json (W N blocks : nat) (max_abs_sum : Z) : string :=
  sync_manifest_to_json (extract_sync_manifest (twoshot_allreduce_f16_body_stmts W N blocks max_abs_sum)).

Definition twoshot_allreduce_f16_labelled (W N blocks threads : nat) (max_abs_sum : Z)
    : mgpu_compile_label * string * string :=
  if twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum then
    let stmts := twoshot_allreduce_f16_body_stmts W N blocks max_abs_sum in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (twoshot_allreduce_packed16_header false W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition twoshot_allreduce_f16_labelled_text (W N blocks threads : nat) (max_abs_sum : Z)
    : mgpu_compile_label * string :=
  if twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum then
    (MgpuProtocolCertified, twoshot_allreduce_packed16_print_module false W N blocks max_abs_sum)
  else
    (MgpuRejected, "").

(** ** 4. Kernel 5: W = 2^k Recursive-Doubling Hypercube Tree AllReduce
          ([@kcert_tree_allreduce_f32], [O(log W)] rounds, [W in {2, 4, 8}]) *)

Definition tree_allreduce_f32_gateb (W N blocks threads : nat) : bool :=
  let k := Nat.log2 W in
  ((2 <=? W) && (W <=? 8) && (Nat.pow 2 k =? W) && (1 <=? k) &&
   (0 <? N) && (N mod 4 =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  mgpu_protocol_ok tree_rank (tree_allreduce_protocol k (fun _ => 0)).

(** Structured [list mlir_stmt] AST for one recursive-doubling butterfly exchange
    round [s in 0 .. k - 1]:
    - hypercube neighbor [peer_s = rank XOR 2^s]
    - [.sys] acquire [(peer_s, ep = epoch_base + (s + 1))]
    - [CRemoteAdd]: [self_stg[slot s] + peer_stg[slot s] -> self_stg[slot (s + 1)]]
      (writing directly to [%out] on the final round [s = k - 1])
    - settle ([SettleCta] if [blocks = 1] else [SettleGrid])
    - leader [.sys] release [(self, ep = epoch_base + (s + 2))]. *)
Definition tree_round_stmts (W k n_vec blocks s : nat) : list mlir_stmt :=
  let ss := kmgpu_nat s in
  let mask := Nat.pow 2 s in
  let is_last := Nat.eqb (s + 1) k in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  let src_slot_off := (s * n_vec)%nat in
  let dst_slot_off := ((s + 1) * n_vec)%nat in
  let w_s := kmgpu_nat W in
  let ep_acq_off := (s + 1)%nat in
  let ep_rel_off := (s + 2)%nat in
  [MsRawLocal
     (kmgpu_l6 ("// Round " ++ ss ++ " of " ++ kmgpu_nat k ++ ": hypercube peer = rank XOR " ++ kmgpu_nat mask ++ ", acquire ep+" ++ kmgpu_nat ep_acq_off ++ ", release ep+" ++ kmgpu_nat ep_rel_off) ++
      kmgpu_l6 ("%r" ++ ss ++ "_mask = arith.constant " ++ kmgpu_nat mask ++ " : i32") ++
      kmgpu_l6 ("%r" ++ ss ++ "_peer_i32 = arith.xori %rank, %r" ++ ss ++ "_mask : i32") ++
      kmgpu_l6 ("%r" ++ ss ++ "_peer_idx = arith.index_cast %r" ++ ss ++ "_peer_i32 : i32 to index") ++
      kmgpu_l6 ("%r" ++ ss ++ "_pstg_raw = memref.load %peer_bufs[%r" ++ ss ++ "_peer_idx] : memref<" ++ w_s ++ "xi64>") ++
      kmgpu_l6 ("%r" ++ ss ++ "_pstg_ptr = llvm.inttoptr %r" ++ ss ++ "_pstg_raw : i64 to !llvm.ptr<1>") ++
      kmgpu_l6 ("%r" ++ ss ++ "_psig_raw = memref.load %sig_bufs[%r" ++ ss ++ "_peer_idx] : memref<" ++ w_s ++ "xi64>") ++
      kmgpu_l6 ("%r" ++ ss ++ "_psig_ptr = llvm.inttoptr %r" ++ ss ++ "_psig_raw : i64 to !llvm.ptr<1>") ++
      kmgpu_l6 ("%r" ++ ss ++ "_ep_acq_c = arith.constant " ++ kmgpu_nat ep_acq_off ++ " : i32") ++
      kmgpu_l6 ("%r" ++ ss ++ "_ep_acq = arith.addi %epoch_base, %r" ++ ss ++ "_ep_acq_c : i32") ++
      kmgpu_l6 ("%r" ++ ss ++ "_ep_rel_c = arith.constant " ++ kmgpu_nat ep_rel_off ++ " : i32") ++
      kmgpu_l6 ("%r" ++ ss ++ "_ep_rel = arith.addi %epoch_base, %r" ++ ss ++ "_ep_rel_c : i32"));
   MsIf "scf.if %is_tid0"
     [MsSyncAtom (SaSysAcquire ("%r" ++ ss ++ "_psig_ptr") ("%r" ++ ss ++ "_ep_acq"))] [];
   MsSyncAtom (SaGpuSettle SettleCta);
   MsRawLocal
     (kmgpu_l6 ("%r" ++ ss ++ "_src_off = arith.constant " ++ kmgpu_nat src_slot_off ++ " : i64") ++
      kmgpu_l6 ("%r" ++ ss ++ "_self_src = llvm.getelementptr inbounds %self_stg_ptr[%r" ++ ss ++ "_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l6 ("%r" ++ ss ++ "_peer_src = llvm.getelementptr inbounds %r" ++ ss ++ "_pstg_ptr[%r" ++ ss ++ "_src_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      (if is_last then ""
       else
         kmgpu_l6 ("%r" ++ ss ++ "_dst_off = arith.constant " ++ kmgpu_nat dst_slot_off ++ " : i64") ++
         kmgpu_l6 ("%r" ++ ss ++ "_self_dst = llvm.getelementptr inbounds %self_stg_ptr[%r" ++ ss ++ "_dst_off] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>")) ++
      kmgpu_l6 ("scf.for %r" ++ ss ++ "_iv = %gid to %cN_vec step %total_threads {") ++
      kmgpu_l8 ("%r" ++ ss ++ "_i64 = arith.index_cast %r" ++ ss ++ "_iv : index to i64") ++
      kmgpu_l8 ("%r" ++ ss ++ "_sp = llvm.getelementptr inbounds %r" ++ ss ++ "_self_src[%r" ++ ss ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%r" ++ ss ++ "_pp = llvm.getelementptr inbounds %r" ++ ss ++ "_peer_src[%r" ++ ss ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
      kmgpu_l8 ("%r" ++ ss ++ "_sv = llvm.load %r" ++ ss ++ "_sp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%r" ++ ss ++ "_pv = llvm.load %r" ++ ss ++ "_pp {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
      kmgpu_l8 ("%r" ++ ss ++ "_sum = arith.addf %r" ++ ss ++ "_sv, %r" ++ ss ++ "_pv : vector<4xf32>") ++
      (if is_last then
         kmgpu_l8 ("%r" ++ ss ++ "_op = llvm.getelementptr inbounds %out_ptr[%r" ++ ss ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l8 ("llvm.store %r" ++ ss ++ "_sum, %r" ++ ss ++ "_op {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>")
       else
         kmgpu_l8 ("%r" ++ ss ++ "_dp = llvm.getelementptr inbounds %r" ++ ss ++ "_self_dst[%r" ++ ss ++ "_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l8 ("llvm.store %r" ++ ss ++ "_sum, %r" ++ ss ++ "_dp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>")) ++
      kmgpu_l6 "}");
   MsSyncAtom (SaGpuSettle sc);
   MsIf "scf.if %is_leader"
     [MsSyncAtom (SaSysRelease "%self_sig_ptr" ("%r" ++ ss ++ "_ep_rel"))] []].

Definition tree_allreduce_f32_header (W N blocks : nat) : string :=
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_tree_allreduce_f32(" ++
  "%in: memref<" ++ n_s ++ "xf32>, " ++
  "%out: memref<" ++ n_s ++ "xf32>, " ++
  "%peer_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition tree_allreduce_f32_body_stmts (W N blocks : nat) : list mlir_stmt :=
  let k := Nat.log2 W in
  let n_s := kmgpu_nat N in
  let w_s := kmgpu_nat W in
  let n_vec := (N / 4)%nat in
  let is_single := Nat.eqb blocks 1 in
  let sc := if is_single then SettleCta else SettleGrid in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let prologue :=
    kmgpu_l6 ("// kcert.protocol = tree_allreduce_protocol (W=" ++ w_s ++ ", k=" ++ kmgpu_nat k ++ " rounds)") ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%bdim = gpu.block_dim  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
    kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
    kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 ("%cN_vec = arith.constant " ++ kmgpu_nat n_vec ++ " : index") ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%ep_init = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 ("%cExitEp = arith.constant " ++ kmgpu_nat (k + 1) ++ " : i32") ++
    kmgpu_l6 "%ep_exit = arith.addi %epoch_base, %cExitEp : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kgrid_extract ++
    kmgpu_l6 ("%in_i = memref.extract_aligned_pointer_as_index %in : memref<" ++ n_s ++ "xf32> -> index") ++
    kmgpu_l6 "%in_q = arith.index_cast %in_i : index to i64" ++
    kmgpu_l6 "%in_ptr = llvm.inttoptr %in_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%out_i = memref.extract_aligned_pointer_as_index %out : memref<" ++ n_s ++ "xf32> -> index") ++
    kmgpu_l6 "%out_q = arith.index_cast %out_i : index to i64" ++
    kmgpu_l6 "%out_ptr = llvm.inttoptr %out_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_stg_raw = memref.load %peer_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_stg_ptr = llvm.inttoptr %self_stg_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" in
  let phase0_copy :=
    kmgpu_l6 "// Phase 0: Stage local %in into self_stg[slot 0], settle, release ep+1" ++
    kmgpu_l6 "scf.for %p0_iv = %gid to %cN_vec step %total_threads {" ++
    kmgpu_l8 "%p0_i64 = arith.index_cast %p0_iv : index to i64" ++
    kmgpu_l8 "%p0_ip = llvm.getelementptr inbounds %in_ptr[%p0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%p0_sp = llvm.getelementptr inbounds %self_stg_ptr[%p0_i64] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>" ++
    kmgpu_l8 "%p0_v = llvm.load %p0_ip {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>" ++
    kmgpu_l8 "llvm.store %p0_v, %p0_sp {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>" ++
    kmgpu_l6 "}" in
  let phase0_stmts : list mlir_stmt :=
    [MsRawLocal (prologue ++ phase0_copy);
     MsSyncAtom (SaGpuSettle sc);
     MsIf "scf.if %is_leader" [MsSyncAtom (SaSysRelease "%self_sig_ptr" "%ep_init")] []] in
  let rounds_stmts : list mlir_stmt :=
    List.concat (map (tree_round_stmts W k n_vec blocks) (seq 0 k)) in
  let exit_tail_stmts : list mlir_stmt :=
    [MsRawLocal
       (kmgpu_l6 ("// Exit tail: acquire all " ++ kmgpu_nat k ++ " hypercube neighbors at ep+" ++ kmgpu_nat (k + 1)));
     MsIf "scf.if %is_tid0"
       (map (fun s => MsSyncAtom (SaExitAcquire ("%r" ++ kmgpu_nat s ++ "_psig_ptr") "%ep_exit"))
            (seq 0 k)) [];
     MsSyncAtom (SaGpuSettle SettleCta)] in
  app phase0_stmts (app rounds_stmts exit_tail_stmts).

Definition tree_allreduce_f32_print_module (W N blocks : nat) : string :=
  kmgpu_wrap_module
    (tree_allreduce_f32_header W N blocks)
    (render_mlir_stmts (tree_allreduce_f32_body_stmts W N blocks)).

Definition tree_allreduce_f32_sync_manifest_json (W N blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (tree_allreduce_f32_body_stmts W N blocks)).

Definition tree_allreduce_f32_labelled (W N blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if tree_allreduce_f32_gateb W N blocks threads then
    let stmts := tree_allreduce_f32_body_stmts W N blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (tree_allreduce_f32_header W N blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition tree_allreduce_f32_labelled_text (W N blocks threads : nat)
    : mgpu_compile_label * string :=
  if tree_allreduce_f32_gateb W N blocks threads then
    (MgpuProtocolCertified, tree_allreduce_f32_print_module W N blocks)
  else
    (MgpuRejected, "").

(** ** 5. Kernel 6: Variable-Length Prefix-Sum Disjoint [CRemoteWrite] MoE
          All-to-All Dispatch/Combine ([@kcert_moe_alltoall_f32], [2 <= W <= 8]) *)

Definition moe_canonical_offsets (_ s : nat) : nat := s.
Definition moe_canonical_lens (_ _ : nat) : nat := 1%nat.

Definition moe_alltoall_f32_gateb (W max_tokens hidden_dim blocks threads : nat) : bool :=
  ((2 <=? W) && (W <=? 8) && (0 <? max_tokens) && (0 <? hidden_dim) &&
   (hidden_dim mod 4 =? 0) &&
   (1 <=? blocks) && (32 <=? threads) && (threads <=? 1024))%nat &&
  mgpu_protocol_ok moe_rank
    (moe_alltoall_protocol W W moe_canonical_offsets moe_canonical_lens (fun _ _ => 0)).

Definition moe_alltoall_f32_header (W max_tokens hidden_dim blocks : nat) : string :=
  let w_s := kmgpu_nat W in
  let send_elems := (max_tokens * hidden_dim)%nat in
  let is_single := Nat.eqb blocks 1 in
  "gpu.func @kcert_moe_alltoall_f32(" ++
  "%send_buf: memref<" ++ kmgpu_nat send_elems ++ "xf32>, " ++
  "%peer_recv_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%send_offsets: memref<" ++ w_s ++ "xi32>, " ++
  "%send_counts: memref<" ++ w_s ++ "xi32>, " ++
  "%dst_offsets: memref<" ++ w_s ++ "xi32>, " ++
  "%sig_bufs: memref<" ++ w_s ++ "xi64>, " ++
  "%rank: i32, " ++
  "%epoch_base: i32" ++
  (if is_single then ") kernel" else ", " ++ grid_counter_name ++ ": " ++ grid_counter_type ++ ") kernel").

Definition moe_alltoall_f32_body_stmts (W max_tokens hidden_dim blocks : nat) : list mlir_stmt :=
  let w_s := kmgpu_nat W in
  let send_elems := (max_tokens * hidden_dim)%nat in
  let d_vec := (hidden_dim / 4)%nat in
  let is_single := Nat.eqb blocks 1 in
  let kgrid_extract :=
    if is_single then ""
    else
      kmgpu_l6 ("%kgrid_i = memref.extract_aligned_pointer_as_index " ++ grid_counter_name ++ " : " ++ grid_counter_type ++ " -> index") ++
      kmgpu_l6 "%kgrid_q = arith.index_cast %kgrid_i : index to i64" ++
      kmgpu_l6 "%kgrid_p = llvm.inttoptr %kgrid_q : i64 to !llvm.ptr<1>" in
  let push_all_experts :=
    kmgpu_concat
      (map (fun d =>
         let ds := kmgpu_nat d in
         kmgpu_l6 ("// Disjoint P2P CRemoteWrite dispatch to expert rank " ++ ds) ++
         kmgpu_l6 ("%d_idx_" ++ ds ++ " = arith.constant " ++ ds ++ " : index") ++
         kmgpu_l6 ("%s_off32_" ++ ds ++ " = memref.load %send_offsets[%d_idx_" ++ ds ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%s_cnt32_" ++ ds ++ " = memref.load %send_counts[%d_idx_" ++ ds ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%d_off32_" ++ ds ++ " = memref.load %dst_offsets[%d_idx_" ++ ds ++ "] : memref<" ++ w_s ++ "xi32>") ++
         kmgpu_l6 ("%s_off64_" ++ ds ++ " = arith.extui %s_off32_" ++ ds ++ " : i32 to i64") ++
         kmgpu_l6 ("%d_off64_" ++ ds ++ " = arith.extui %d_off32_" ++ ds ++ " : i32 to i64") ++
         kmgpu_l6 ("%s_cnt_idx_" ++ ds ++ " = arith.index_cast %s_cnt32_" ++ ds ++ " : i32 to index") ++
         kmgpu_l6 ("%s_vbase_" ++ ds ++ " = arith.muli %s_off64_" ++ ds ++ ", %cD_vec_i64 : i64") ++
         kmgpu_l6 ("%d_vbase_" ++ ds ++ " = arith.muli %d_off64_" ++ ds ++ ", %cD_vec_i64 : i64") ++
         kmgpu_l6 ("%n_vecs_" ++ ds ++ " = arith.muli %s_cnt_idx_" ++ ds ++ ", %cD_vec : index") ++
         kmgpu_l6 ("%src_ptr_" ++ ds ++ " = llvm.getelementptr inbounds %send_ptr[%s_vbase_" ++ ds ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l6 ("%dst_ptr_" ++ ds ++ " = llvm.getelementptr inbounds %peer_recv_" ++ ds ++ "[%d_vbase_" ++ ds ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l6 ("scf.for %iv_" ++ ds ++ " = %gid to %n_vecs_" ++ ds ++ " step %total_threads {") ++
         kmgpu_l8 ("%iv64_" ++ ds ++ " = arith.index_cast %iv_" ++ ds ++ " : index to i64") ++
         kmgpu_l8 ("%sp_" ++ ds ++ " = llvm.getelementptr inbounds %src_ptr_" ++ ds ++ "[%iv64_" ++ ds ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l8 ("%dp_" ++ ds ++ " = llvm.getelementptr inbounds %dst_ptr_" ++ ds ++ "[%iv64_" ++ ds ++ "] : (!llvm.ptr<1>, i64) -> !llvm.ptr<1>, vector<4xf32>") ++
         kmgpu_l8 ("%val_" ++ ds ++ " = llvm.load %sp_" ++ ds ++ " {alignment = 16 : i64} : !llvm.ptr<1> -> vector<4xf32>") ++
         kmgpu_l8 ("llvm.store %val_" ++ ds ++ ", %dp_" ++ ds ++ " {alignment = 16 : i64} : vector<4xf32>, !llvm.ptr<1>") ++
         kmgpu_l6 "}")
       (seq 0 W)) in
  let prologue :=
    kmgpu_l6 ("// kcert.protocol = moe_alltoall_protocol (W=" ++ w_s ++ ", D=" ++ kmgpu_nat hidden_dim ++ ")") ++
    kmgpu_l6 "%bid = gpu.block_id  x" ++
    kmgpu_l6 "%tid = gpu.thread_id  x" ++
    kmgpu_l6 "%bdim = gpu.block_dim  x" ++
    kmgpu_l6 "%gdim = gpu.grid_dim  x" ++
    kmgpu_l6 "%bid_bdim = arith.muli %bid, %bdim : index" ++
    kmgpu_l6 "%gid = arith.addi %bid_bdim, %tid : index" ++
    kmgpu_l6 "%total_threads = arith.muli %gdim, %bdim : index" ++
    kmgpu_l6 "%c0_idx = arith.constant 0 : index" ++
    kmgpu_l6 ("%cD_vec = arith.constant " ++ kmgpu_nat d_vec ++ " : index") ++
    kmgpu_l6 ("%cD_vec_i64 = arith.constant " ++ kmgpu_nat d_vec ++ " : i64") ++
    kmgpu_l6 "%c1_i32 = arith.constant 1 : i32" ++
    kmgpu_l6 "%ep1 = arith.addi %epoch_base, %c1_i32 : i32" ++
    kmgpu_l6 "%is_tid0 = arith.cmpi eq, %tid, %c0_idx : index" ++
    kmgpu_l6 "%is_bid0 = arith.cmpi eq, %bid, %c0_idx : index" ++
    kmgpu_l6 "%is_leader = arith.andi %is_bid0, %is_tid0 : i1" ++
    kmgpu_l6 "%rank_idx = arith.index_cast %rank : i32 to index" ++
    kgrid_extract ++
    kmgpu_l6 ("%send_i = memref.extract_aligned_pointer_as_index %send_buf : memref<" ++ kmgpu_nat send_elems ++ "xf32> -> index") ++
    kmgpu_l6 "%send_q = arith.index_cast %send_i : index to i64" ++
    kmgpu_l6 "%send_ptr = llvm.inttoptr %send_q : i64 to !llvm.ptr<1>" ++
    kmgpu_l6 ("%self_sig_raw = memref.load %sig_bufs[%rank_idx] : memref<" ++ w_s ++ "xi64>") ++
    kmgpu_l6 "%self_sig_ptr = llvm.inttoptr %self_sig_raw : i64 to !llvm.ptr<1>" ++
    kmgpu_preload_ptrs W "%peer_recv_bufs" "peer_recv" ++
    kmgpu_preload_ptrs W "%sig_bufs" "sig_ptr" in
  app
    [MsRawLocal
       (prologue ++ push_all_experts ++
        kmgpu_l6 "// Phase 2: Settle + .sys release + all-peer .sys acquire exit bracket (ep1)")]
    (twoshot_sync_gen_stmts W blocks true "moe" "%ep1").

Definition moe_alltoall_f32_print_module (W max_tokens hidden_dim blocks : nat) : string :=
  kmgpu_wrap_module
    (moe_alltoall_f32_header W max_tokens hidden_dim blocks)
    (render_mlir_stmts (moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks)).

Definition moe_alltoall_f32_sync_manifest_json (W max_tokens hidden_dim blocks : nat) : string :=
  sync_manifest_to_json (extract_sync_manifest (moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks)).

Definition moe_alltoall_f32_labelled (W max_tokens hidden_dim blocks threads : nat)
    : mgpu_compile_label * string * string :=
  if moe_alltoall_f32_gateb W max_tokens hidden_dim blocks threads then
    let stmts := moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks in
    (MgpuProtocolCertified,
     kmgpu_wrap_module (moe_alltoall_f32_header W max_tokens hidden_dim blocks) (render_mlir_stmts stmts),
     sync_manifest_to_json (extract_sync_manifest stmts))
  else
    (MgpuRejected, "", "").

Definition moe_alltoall_f32_labelled_text (W max_tokens hidden_dim blocks threads : nat)
    : mgpu_compile_label * string :=
  if moe_alltoall_f32_gateb W max_tokens hidden_dim blocks threads then
    (MgpuProtocolCertified, moe_alltoall_f32_print_module W max_tokens hidden_dim blocks)
  else
    (MgpuRejected, "").

(** ** 6. Protocol Soundness Theorems (Zero Custom Axioms, Closed Under Global Context) *)

(** *** 6a. Hopper TMA Two-Shot FP32 AllReduce *)

Theorem hopper_tma_twoshot_allreduce_f32_certified_implies_protocol_ok :
  forall W N blocks threads text,
    hopper_tma_twoshot_allreduce_f32_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    (2 <= W /\ W <= 8 /\ 0 < N /\ N mod (W * 4) = 0 /\
     1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
    (forall val,
       let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
       mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W val) = true).
Proof.
  intros W N blocks threads text Heq.
  unfold hopper_tma_twoshot_allreduce_f32_labelled_text in Heq.
  destruct (hopper_tma_twoshot_allreduce_f32_gateb W N blocks threads) eqn:Hg; [| discriminate].
  unfold hopper_tma_twoshot_allreduce_f32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 HW2] HN] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hmod.
  split; [repeat split; assumption |].
  intro val. apply twoshot_push_protocol_with_settle_ok. lia.
Qed.

Theorem hopper_tma_twoshot_allreduce_f32_certified_implies_semantic_ok :
  forall W N blocks threads text,
    hopper_tma_twoshot_allreduce_f32_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    forall val,
      let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
      protocol_semantic_ok (twoshot_push_protocol_with_settle kind W val) /\
      protocol_matches_clause ClauseTmaAsyncSys (twoshot_push_protocol_with_settle kind W val).
Proof.
  intros W N blocks threads text Heq val.
  destruct (hopper_tma_twoshot_allreduce_f32_certified_implies_protocol_ok _ _ _ _ _ Heq)
    as [_ Hok].
  split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok val).
  - exact I.
Qed.

(** *** 6b. Hopper WGMMA BF16 Tile-Pipelined GEMM + ReduceScatter *)

Theorem hopper_wgmma_gemm_reducescatter_bf16_certified_implies_protocol_ok :
  forall W M N K blocks text,
    hopper_wgmma_gemm_reducescatter_bf16_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
    (2 <= W /\ W <= 8 /\ 0 < M /\ 0 < N /\ 0 < K /\
     M mod (W * 64) = 0 /\ N mod 64 = 0 /\ K mod 16 = 0 /\
     1 <= blocks /\ 1 <= (M / 64) * (N / 64))%nat /\
    (forall gemm_fn,
       mgpu_protocol_ok grs_rank (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn) = true).
Proof.
  intros W M N K blocks text Heq.
  unfold hopper_wgmma_gemm_reducescatter_bf16_labelled_text in Heq.
  destruct (hopper_wgmma_gemm_reducescatter_bf16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  unfold hopper_wgmma_gemm_reducescatter_bf16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 HW2] HM] HN] HK] HMmod] HNmod] HKmod] Hblk] _].
  apply Nat.leb_le in HW1, HW2, Hblk.
  apply Nat.eqb_eq in HMmod, HNmod, HKmod.
  apply Nat.ltb_lt in HM, HN, HK.
  assert (Hm_pos : (1 <= M / 64)%nat).
  { pose proof (hopper_div_pos_of_mod_zero M (W * 64) HM ltac:(lia) HMmod) as Hq.
    pose proof (Nat.div_mod M (W * 64) ltac:(lia)) as Hdm.
    rewrite HMmod in Hdm.
    assert (HM_ge : (64 <= M)%nat) by nia.
    pose proof (Nat.div_mod M 64 ltac:(lia)) as Hdm2.
    pose proof (Nat.mod_upper_bound M 64 ltac:(lia)).
    lia. }
  assert (Hn_pos : (1 <= N / 64)%nat)
    by (apply hopper_div_pos_of_mod_zero; [exact HN | lia | exact HNmod]).
  assert (HT_pos : (1 <= (M / 64) * (N / 64))%nat) by nia.
  split; [repeat split; assumption |].
  intro gemm_fn.
  apply pipelined_gemm_rs_protocol_ok; lia.
Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_certified_implies_semantic_ok :
  forall W M N K blocks text,
    hopper_wgmma_gemm_reducescatter_bf16_labelled_text W M N K blocks = (MgpuProtocolCertified, text) ->
    forall gemm_fn,
      protocol_semantic_ok (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn) /\
      protocol_matches_clause ClauseTmaAsyncSys
        (pipelined_gemm_rs_protocol W ((M / 64) * (N / 64)) gemm_fn).
Proof.
  intros W M N K blocks text Heq gemm_fn.
  destruct (hopper_wgmma_gemm_reducescatter_bf16_certified_implies_protocol_ok _ _ _ _ _ _ Heq)
    as [_ Hok].
  split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok gemm_fn).
  - exact I.
Qed.

(** *** 6c. Packed BF16 Two-Shot AllReduce *)

Theorem twoshot_allreduce_bf16_certified_implies_protocol_ok :
  forall W N blocks threads text,
    twoshot_allreduce_bf16_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    (2 <= W /\ W <= 8 /\ 0 < N /\ N mod (W * 8) = 0 /\
     1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
    (forall val,
       let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
       mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W val) = true).
Proof.
  intros W N blocks threads text Heq.
  unfold twoshot_allreduce_bf16_labelled_text in Heq.
  destruct (twoshot_allreduce_bf16_gateb W N blocks threads) eqn:Hg; [| discriminate].
  unfold twoshot_allreduce_bf16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 HW2] HN] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hmod.
  split; [repeat split; assumption |].
  intro val. apply twoshot_push_protocol_with_settle_ok. lia.
Qed.

Theorem twoshot_allreduce_bf16_certified_implies_semantic_ok :
  forall W N blocks threads text,
    twoshot_allreduce_bf16_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    forall val,
      let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
      protocol_semantic_ok (twoshot_push_protocol_with_settle kind W val) /\
      protocol_no_async (twoshot_push_protocol_with_settle kind W val).
Proof.
  intros W N blocks threads text Heq val.
  destruct (twoshot_allreduce_bf16_certified_implies_protocol_ok _ _ _ _ _ Heq)
    as [_ Hok].
  split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok val).
  - apply twoshot_push_protocol_with_settle_no_async.
Qed.

(** *** 6d. Packed FP16 Two-Shot AllReduce (with 65504 No-Overflow Guard) *)

Theorem twoshot_allreduce_f16_certified_implies_protocol_ok :
  forall W N blocks threads (max_abs_sum : Z) text,
    twoshot_allreduce_f16_labelled_text W N blocks threads max_abs_sum = (MgpuProtocolCertified, text) ->
    (2 <= W /\ W <= 8 /\ 0 < N /\ N mod (W * 8) = 0 /\
     1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
    (0 <= max_abs_sum /\
     2048 * max_abs_sum < (2048 - Z.of_nat (W - 1)) * fp16_max_finite_Z - 1 /\
     max_abs_sum < fp16_max_finite_Z)%Z /\
    (forall val,
       let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
       mgpu_protocol_ok ts_rank (twoshot_push_protocol_with_settle kind W val) = true).
Proof.
  intros W N blocks threads max_abs_sum text Heq.
  unfold twoshot_allreduce_f16_labelled_text in Heq.
  destruct (twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum) eqn:Hg; [| discriminate].
  unfold twoshot_allreduce_f16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[HW1 HW2] HN] Hmod] Hblk] Hth1] Hth2] [Hnn Hov]] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hmod.
  apply Z.leb_le in Hnn.
  apply Z.ltb_lt in Hov.
  assert (Hlt_fmax : (max_abs_sum < fp16_max_finite_Z)%Z) by (unfold fp16_max_finite_Z in *; lia).
  split; [repeat split; assumption |].
  split; [repeat split; assumption |].
  intro val. apply twoshot_push_protocol_with_settle_ok. lia.
Qed.

Theorem twoshot_allreduce_f16_certified_implies_semantic_ok :
  forall W N blocks threads (max_abs_sum : Z) text,
    twoshot_allreduce_f16_labelled_text W N blocks threads max_abs_sum = (MgpuProtocolCertified, text) ->
    (0 <= max_abs_sum /\
     2048 * max_abs_sum < (2048 - Z.of_nat (W - 1)) * 65504 - 1 /\
     max_abs_sum < 65504)%Z /\
    (forall val,
       let kind := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
       protocol_semantic_ok (twoshot_push_protocol_with_settle kind W val) /\
       protocol_no_async (twoshot_push_protocol_with_settle kind W val)).
Proof.
  intros W N blocks threads max_abs_sum text Heq.
  destruct (twoshot_allreduce_f16_certified_implies_protocol_ok _ _ _ _ _ _ Heq)
    as [_ [Hov Hok]].
  split; [exact Hov |].
  intro val. split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok val).
  - apply twoshot_push_protocol_with_settle_no_async.
Qed.

(** Numerical bridge linking the emitter's [fp16_max_finite_Z = 65504] guard directly
    to [CollectiveMultiPrecBounds.fmax_f16_eq_65504]. *)
Lemma fp16_max_finite_Z_matches_fmax_f16 :
  (IZR fp16_max_finite_Z = fmax_f16)%R.
Proof.
  rewrite fmax_f16_eq_65504. reflexivity.
Qed.

(** Exact numerical soundness theorem linking the decidable [bool] gate
    [twoshot_allreduce_f16_gateb] directly to the real-valued no-overflow
    hypothesis of [CollectiveMultiPrecBounds.fp16_native_allreduce_envelope]
    (with [d_cap = W - 1], [u_f16 = 2^-11], [eta_f16 = 2^-25], [fmax_f16 = 65504]). *)
Theorem twoshot_allreduce_f16_gate_implies_fp16_no_overflow :
  forall W N blocks threads (max_abs_sum : Z) (S : R),
    twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum = true ->
    (0 <= S <= IZR max_abs_sum)%R ->
    (INR (W - 1) * u_f16 < 1)%R /\
    ((1 + gamma_f16 (W - 1)) * S +
      (INR (W - 1) / (1 - INR (W - 1) * u_f16)) * eta_f16 < fmax_f16)%R.
Proof.
  intros W N blocks threads max_abs_sum S Hg [_ HS].
  unfold twoshot_allreduce_f16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[HW1 HW2] _] _] _] _] _] [Hnn Hov]] _].
  apply Nat.leb_le in HW1, HW2.
  apply Z.leb_le in Hnn.
  apply Z.ltb_lt in Hov.
  unfold fp16_max_finite_Z in Hov.
  assert (Hwm1_bounds : (1 <= Z.of_nat (W - 1) <= 7)%Z) by lia.
  assert (Hwm1_R : (1 <= INR (W - 1) <= 7)%R).
  { rewrite INR_IZR_INZ. split; apply IZR_le; lia. }
  assert (Hu_val : (u_f16 = / 2048)%R).
  { rewrite u_f16_eq. cbn. lra. }
  assert (Heta_val : (eta_f16 = / 33554432)%R).
  { rewrite eta_f16_eq. cbn. lra. }
  assert (Hden_pos : (0 < 1 - INR (W - 1) * u_f16)%R).
  { rewrite Hu_val. lra. }
  split; [rewrite Hu_val; lra |].
  rewrite fmax_f16_eq_65504.
  unfold gamma_f16, gamma_fmt.
  change (u_fmt f16_fmt) with u_f16.
  assert (Hhov_R : (IZR (2048 * max_abs_sum) < IZR ((2048 - Z.of_nat (W - 1)) * 65504 - 1))%R).
  { apply IZR_lt. exact Hov. }
  repeat (rewrite mult_IZR in Hhov_R || rewrite minus_IZR in Hhov_R).
  rewrite <- INR_IZR_INZ in Hhov_R.
  assert (Hlhs_eq :
    ((1 + INR (W - 1) * u_f16 / (1 - INR (W - 1) * u_f16)) * S +
      INR (W - 1) / (1 - INR (W - 1) * u_f16) * eta_f16
     = (2048 * S + 2048 * INR (W - 1) * eta_f16) / (2048 - INR (W - 1)))%R).
  { rewrite Hu_val. field. lra. }
  rewrite Hlhs_eq, Heta_val.
  apply (Rmult_lt_reg_r (2048 - INR (W - 1))); [lra |].
  unfold Rdiv.
  rewrite Rmult_assoc, Rinv_l, Rmult_1_r by lra.
  lra.
Qed.

(** *** 6e. W = 2^k Hypercube Tree AllReduce *)

Theorem tree_allreduce_f32_certified_implies_protocol_ok :
  forall W N blocks threads text,
    tree_allreduce_f32_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    let k := Nat.log2 W in
    (2 <= W /\ W <= 8 /\ Nat.pow 2 k = W /\ 1 <= k /\
     0 < N /\ N mod 4 = 0 /\
     1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
    (forall init_val,
       mgpu_protocol_ok tree_rank (tree_allreduce_protocol k init_val) = true).
Proof.
  intros W N blocks threads text Heq k.
  unfold tree_allreduce_f32_labelled_text in Heq.
  destruct (tree_allreduce_f32_gateb W N blocks threads) eqn:Hg; [| discriminate].
  unfold tree_allreduce_f32_gateb in Hg.
  fold k in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 HW2] Hpow] Hk] HN] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hk, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in HN.
  apply Nat.eqb_eq in Hpow, Hmod.
  split; [repeat split; assumption |].
  intro init_val.
  apply tree_allreduce_protocol_ok. exact Hk.
Qed.

Theorem tree_allreduce_f32_certified_implies_semantic_ok :
  forall W N blocks threads text,
    tree_allreduce_f32_labelled_text W N blocks threads = (MgpuProtocolCertified, text) ->
    let k := Nat.log2 W in
    forall init_val,
      protocol_semantic_ok (tree_allreduce_protocol k init_val) /\
      protocol_no_async (tree_allreduce_protocol k init_val).
Proof.
  intros W N blocks threads text Heq k init_val.
  destruct (tree_allreduce_f32_certified_implies_protocol_ok _ _ _ _ _ Heq)
    as [_ Hok].
  split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok init_val).
  - apply tree_allreduce_protocol_no_async.
Qed.

(** *** 6f. MoE Expert-Parallel Variable-Length Prefix-Sum All-to-All *)

Theorem moe_alltoall_f32_certified_implies_protocol_ok :
  forall W max_tokens hidden_dim blocks threads text,
    moe_alltoall_f32_labelled_text W max_tokens hidden_dim blocks threads = (MgpuProtocolCertified, text) ->
    (2 <= W /\ W <= 8 /\ 0 < max_tokens /\ 0 < hidden_dim /\
     hidden_dim mod 4 = 0 /\
     1 <= blocks /\ 32 <= threads /\ threads <= 1024)%nat /\
    (forall S offsets lens payload,
       (1 <= S)%nat ->
       moe_offsets_valid W S offsets lens ->
       mgpu_protocol_ok moe_rank (moe_alltoall_protocol W S offsets lens payload) = true).
Proof.
  intros W max_tokens hidden_dim blocks threads text Heq.
  unfold moe_alltoall_f32_labelled_text in Heq.
  destruct (moe_alltoall_f32_gateb W max_tokens hidden_dim blocks threads) eqn:Hg; [| discriminate].
  unfold moe_alltoall_f32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[HW1 HW2] Htok] Hdim] Hmod] Hblk] Hth1] Hth2] _].
  apply Nat.leb_le in HW1, HW2, Hblk, Hth1, Hth2.
  apply Nat.ltb_lt in Htok, Hdim.
  apply Nat.eqb_eq in Hmod.
  split; [repeat split; assumption |].
  intros S offsets lens payload HS Hval.
  apply moe_alltoall_protocol_ok; [lia | exact HS | exact Hval].
Qed.

Theorem moe_alltoall_f32_certified_implies_semantic_ok :
  forall W max_tokens hidden_dim blocks threads text,
    moe_alltoall_f32_labelled_text W max_tokens hidden_dim blocks threads = (MgpuProtocolCertified, text) ->
    forall S offsets lens payload,
      (1 <= S)%nat ->
      moe_offsets_valid W S offsets lens ->
      protocol_semantic_ok (moe_alltoall_protocol W S offsets lens payload) /\
      protocol_no_async (moe_alltoall_protocol W S offsets lens payload).
Proof.
  intros W max_tokens hidden_dim blocks threads text Heq S offsets lens payload HS Hval.
  destruct (moe_alltoall_f32_certified_implies_protocol_ok _ _ _ _ _ _ Heq)
    as [_ Hok].
  split.
  - eapply mgpu_protocol_ok_implies_semantic_ok. exact (Hok S offsets lens payload HS Hval).
  - apply moe_alltoall_protocol_no_async.
Qed.

(** ** 7. Negative Gate Rejection Theorems *)

Theorem hopper_tma_twoshot_allreduce_f32_rejects_W1 :
  hopper_tma_twoshot_allreduce_f32_labelled_text 1 1024 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem hopper_tma_twoshot_allreduce_f32_rejects_misaligned :
  hopper_tma_twoshot_allreduce_f32_labelled_text 4 1000 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_rejects_W1 :
  hopper_wgmma_gemm_reducescatter_bf16_labelled_text 1 256 256 256 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_rejects_misaligned_K :
  hopper_wgmma_gemm_reducescatter_bf16_labelled_text 2 256 256 24 16 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_bf16_rejects_W1 :
  twoshot_allreduce_bf16_labelled_text 1 1024 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_bf16_rejects_misaligned :
  twoshot_allreduce_bf16_labelled_text 2 100 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_f16_rejects_W1 :
  twoshot_allreduce_f16_labelled_text 1 1024 1 128 1024%Z = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_f16_rejects_overflow :
  twoshot_allreduce_f16_labelled_text 2 1024 1 128 65504%Z = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_f16_rejects_rounding_overflow_w4 :
  twoshot_allreduce_f16_labelled_text 4 1024 1 128 65489%Z = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem twoshot_allreduce_f16_rejects_negative_bound :
  twoshot_allreduce_f16_labelled_text 2 1024 1 128 (-1)%Z = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tree_allreduce_f32_rejects_W1 :
  tree_allreduce_f32_labelled_text 1 1024 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tree_allreduce_f32_rejects_non_pow2_W3 :
  tree_allreduce_f32_labelled_text 3 1024 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem tree_allreduce_f32_rejects_non_pow2_W6 :
  tree_allreduce_f32_labelled_text 6 1024 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem moe_alltoall_f32_rejects_W1 :
  moe_alltoall_f32_labelled_text 1 64 128 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

Theorem moe_alltoall_f32_rejects_misaligned_dim :
  moe_alltoall_f32_labelled_text 4 64 10 1 128 = (MgpuRejected, "").
Proof. reflexivity. Qed.

(** ** 8. Protocol-Required Sync-Atom Class Presence & Single-Source-of-Truth AST Correspondence

    Each [*_manifest_complete] theorem proves universally (for all gate-accepted
    parameters) that at least one instance of every protocol-required sync-atom
    class is present in the emitted single-AST manifest; per-site multiplicity
    and ordering are verified separately by the PTX/SASS translation validator. *)

Theorem hopper_tma_twoshot_allreduce_f32_manifest_complete : forall W N blocks threads,
  hopper_tma_twoshot_allreduce_f32_gateb W N blocks threads = true ->
  let m := extract_sync_manifest (hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_async_fence m = true /\
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads Hg.
  unfold hopper_tma_twoshot_allreduce_f32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold hopper_tma_twoshot_allreduce_f32_body_stmts.
  destruct (Nat.eqb W 2); unfold hopper_tma_sync_w2_stmts, hopper_tma_sync_gen_stmts;
  repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_head. apply manifest_has_extract_atom. reflexivity.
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
    apply manifest_has_extract_cons_head. apply manifest_has_extract_atom. reflexivity.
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

Theorem hopper_wgmma_gemm_reducescatter_bf16_manifest_complete : forall W M N K blocks,
  hopper_wgmma_gemm_reducescatter_bf16_gateb W M N K blocks = true ->
  let m := extract_sync_manifest (hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K) in
  manifest_has_async_fence m = true /\
  manifest_has_async_fence_shared m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks Hg.
  unfold hopper_wgmma_gemm_reducescatter_bf16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[HW1 _] _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold hopper_wgmma_gemm_reducescatter_bf16_body_stmts.
  repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. reflexivity.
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
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    do 4 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - do 3 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_for.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
Qed.

Lemma twoshot_allreduce_packed16_manifest_complete : forall is_bf16 W N blocks max_abs_sum,
  (2 <= W)%nat ->
  let m := extract_sync_manifest (twoshot_allreduce_packed16_body_stmts is_bf16 W N blocks max_abs_sum) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros is_bf16 W N blocks max_abs_sum HW1.
  cbn zeta. unfold twoshot_allreduce_packed16_body_stmts.
  destruct (Nat.eqb W 2); repeat match goal with |- _ /\ _ => split end.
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

Theorem twoshot_allreduce_bf16_manifest_complete : forall W N blocks threads,
  twoshot_allreduce_bf16_gateb W N blocks threads = true ->
  let m := extract_sync_manifest (twoshot_allreduce_bf16_body_stmts W N blocks) in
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
  unfold twoshot_allreduce_bf16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[HW1 _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  apply (twoshot_allreduce_packed16_manifest_complete true W N blocks 0%Z HW1).
Qed.

Theorem twoshot_allreduce_f16_manifest_complete : forall W N blocks threads max_abs_sum,
  twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum = true ->
  let m := extract_sync_manifest (twoshot_allreduce_f16_body_stmts W N blocks max_abs_sum) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads max_abs_sum Hg.
  unfold twoshot_allreduce_f16_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[HW1 _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  apply (twoshot_allreduce_packed16_manifest_complete false W N blocks max_abs_sum HW1).
Qed.

Theorem tree_allreduce_f32_manifest_complete : forall W N blocks threads,
  tree_allreduce_f32_gateb W N blocks threads = true ->
  let m := extract_sync_manifest (tree_allreduce_f32_body_stmts W N blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_sys_release m = true /\
  manifest_has_sys_acquire m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads Hg.
  unfold tree_allreduce_f32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[[_ _] _] Hk] _] _] _] _] _] _].
  apply Nat.leb_le in Hk.
  cbn zeta. unfold tree_allreduce_f32_body_stmts.
  repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_l.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_atom. cbn. rewrite settle_scope_eqb_refl. reflexivity.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_app_l.
    do 2 apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_l.
    eapply manifest_has_extract_concat_in with (x := 0%nat); [apply in_seq; lia |].
    unfold tree_round_stmts.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then. apply manifest_has_extract_atom.
    reflexivity.
  - apply manifest_has_extract_app_r. apply manifest_has_extract_app_r.
    apply manifest_has_extract_cons_tail. apply manifest_has_extract_cons_head.
    apply manifest_has_extract_if_then.
    eapply manifest_has_extract_map_in with (x := 0%nat); [apply in_seq; lia |].
    apply manifest_has_extract_atom. reflexivity.
Qed.

Theorem moe_alltoall_f32_manifest_complete : forall W max_tokens hidden_dim blocks threads,
  moe_alltoall_f32_gateb W max_tokens hidden_dim blocks threads = true ->
  let m := extract_sync_manifest (moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks) in
  let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
  manifest_has_gpu_settle_scope sc m = true /\
  manifest_has_gpu_settle_scope SettleCta m = true /\
  manifest_has_gpu_settle m = true /\
  manifest_has_exit_release m = true /\
  manifest_has_exit_acquire m = true.
Proof.
  intros W max_tokens hidden_dim blocks threads Hg.
  unfold moe_alltoall_f32_gateb in Hg.
  repeat rewrite Bool.andb_true_iff in Hg.
  destruct Hg as [[[[[[[[HW1 _] _] _] _] _] _] _] _].
  apply Nat.leb_le in HW1.
  cbn zeta. unfold moe_alltoall_f32_body_stmts.
  repeat match goal with |- _ /\ _ => split end.
  - apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_settle_scope.
  - apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_settle_cta.
  - apply (manifest_has_gpu_settle_of_scope SettleCta).
    apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_settle_cta.
  - apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_exit_release.
  - apply manifest_has_extract_app_r. apply twoshot_sync_gen_has_exit_acquire. lia.
Qed.

Theorem hopper_tma_twoshot_allreduce_f32_labelled_certified :
  forall W N blocks threads mlir manifest,
    hopper_tma_twoshot_allreduce_f32_labelled W N blocks threads =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks) in
    let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mlir = kmgpu_wrap_module (hopper_tma_twoshot_allreduce_f32_header W N blocks)
             (render_mlir_stmts (hopper_tma_twoshot_allreduce_f32_body_stmts W N blocks)) /\
    manifest = sync_manifest_to_json m /\
    hopper_tma_twoshot_allreduce_f32_labelled_text W N blocks threads =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_async_fence m = true /\
    manifest_has_gpu_settle_scope sc m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_sys_release m = true /\
    manifest_has_sys_acquire m = true /\
    manifest_has_exit_release m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads mlir manifest Heq.
  unfold hopper_tma_twoshot_allreduce_f32_labelled in Heq.
  unfold hopper_tma_twoshot_allreduce_f32_labelled_text,
         hopper_tma_twoshot_allreduce_f32_print_module.
  destruct (hopper_tma_twoshot_allreduce_f32_gateb W N blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (hopper_tma_twoshot_allreduce_f32_manifest_complete W N blocks threads Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
  repeat split; try reflexivity; assumption.
Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_labelled_certified :
  forall W M N K blocks mlir manifest,
    hopper_wgmma_gemm_reducescatter_bf16_labelled W M N K blocks =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K) in
    mlir = kmgpu_wrap_module (hopper_wgmma_gemm_reducescatter_bf16_header W M N K)
             (render_mlir_stmts (hopper_wgmma_gemm_reducescatter_bf16_body_stmts W M N K)) /\
    manifest = sync_manifest_to_json m /\
    hopper_wgmma_gemm_reducescatter_bf16_labelled_text W M N K blocks =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_async_fence m = true /\
    manifest_has_async_fence_shared m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_sys_release m = true /\
    manifest_has_sys_acquire m = true /\
    manifest_has_exit_release m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W M N K blocks mlir manifest Heq.
  unfold hopper_wgmma_gemm_reducescatter_bf16_labelled in Heq.
  unfold hopper_wgmma_gemm_reducescatter_bf16_labelled_text,
         hopper_wgmma_gemm_reducescatter_bf16_print_module.
  destruct (hopper_wgmma_gemm_reducescatter_bf16_gateb W M N K blocks) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (hopper_wgmma_gemm_reducescatter_bf16_manifest_complete W M N K blocks Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H0 [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]]].
  repeat split; try reflexivity; assumption.
Qed.

Theorem twoshot_allreduce_bf16_labelled_certified :
  forall W N blocks threads mlir manifest,
    twoshot_allreduce_bf16_labelled W N blocks threads =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (twoshot_allreduce_bf16_body_stmts W N blocks) in
    let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mlir = kmgpu_wrap_module (twoshot_allreduce_packed16_header true W N blocks)
             (render_mlir_stmts (twoshot_allreduce_bf16_body_stmts W N blocks)) /\
    manifest = sync_manifest_to_json m /\
    twoshot_allreduce_bf16_labelled_text W N blocks threads =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_gpu_settle_scope sc m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_sys_release m = true /\
    manifest_has_sys_acquire m = true /\
    manifest_has_exit_release m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads mlir manifest Heq.
  unfold twoshot_allreduce_bf16_labelled in Heq.
  unfold twoshot_allreduce_bf16_labelled_text,
         twoshot_allreduce_packed16_print_module,
         twoshot_allreduce_bf16_body_stmts in *.
  destruct (twoshot_allreduce_bf16_gateb W N blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (twoshot_allreduce_bf16_manifest_complete W N blocks threads Hg) as Hcomp.
  unfold twoshot_allreduce_bf16_body_stmts in Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; try reflexivity; assumption.
Qed.

Theorem twoshot_allreduce_f16_labelled_certified :
  forall W N blocks threads max_abs_sum mlir manifest,
    twoshot_allreduce_f16_labelled W N blocks threads max_abs_sum =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (twoshot_allreduce_f16_body_stmts W N blocks max_abs_sum) in
    let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mlir = kmgpu_wrap_module (twoshot_allreduce_packed16_header false W N blocks)
             (render_mlir_stmts (twoshot_allreduce_f16_body_stmts W N blocks max_abs_sum)) /\
    manifest = sync_manifest_to_json m /\
    twoshot_allreduce_f16_labelled_text W N blocks threads max_abs_sum =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_gpu_settle_scope sc m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_sys_release m = true /\
    manifest_has_sys_acquire m = true /\
    manifest_has_exit_release m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads max_abs_sum mlir manifest Heq.
  unfold twoshot_allreduce_f16_labelled in Heq.
  unfold twoshot_allreduce_f16_labelled_text,
         twoshot_allreduce_packed16_print_module,
         twoshot_allreduce_f16_body_stmts in *.
  destruct (twoshot_allreduce_f16_gateb W N blocks threads max_abs_sum) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (twoshot_allreduce_f16_manifest_complete W N blocks threads max_abs_sum Hg) as Hcomp.
  unfold twoshot_allreduce_f16_body_stmts in Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 [H6 H7]]]]]].
  repeat split; try reflexivity; assumption.
Qed.

Theorem tree_allreduce_f32_labelled_certified :
  forall W N blocks threads mlir manifest,
    tree_allreduce_f32_labelled W N blocks threads =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (tree_allreduce_f32_body_stmts W N blocks) in
    let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mlir = kmgpu_wrap_module (tree_allreduce_f32_header W N blocks)
             (render_mlir_stmts (tree_allreduce_f32_body_stmts W N blocks)) /\
    manifest = sync_manifest_to_json m /\
    tree_allreduce_f32_labelled_text W N blocks threads =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_gpu_settle_scope sc m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_sys_release m = true /\
    manifest_has_sys_acquire m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W N blocks threads mlir manifest Heq.
  unfold tree_allreduce_f32_labelled in Heq.
  unfold tree_allreduce_f32_labelled_text, tree_allreduce_f32_print_module.
  destruct (tree_allreduce_f32_gateb W N blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (tree_allreduce_f32_manifest_complete W N blocks threads Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 [H5 H6]]]]].
  repeat split; try reflexivity; assumption.
Qed.

Theorem moe_alltoall_f32_labelled_certified :
  forall W max_tokens hidden_dim blocks threads mlir manifest,
    moe_alltoall_f32_labelled W max_tokens hidden_dim blocks threads =
      (MgpuProtocolCertified, mlir, manifest) ->
    let m := extract_sync_manifest (moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks) in
    let sc := if Nat.eqb blocks 1 then SettleCta else SettleGrid in
    mlir = kmgpu_wrap_module (moe_alltoall_f32_header W max_tokens hidden_dim blocks)
             (render_mlir_stmts (moe_alltoall_f32_body_stmts W max_tokens hidden_dim blocks)) /\
    manifest = sync_manifest_to_json m /\
    moe_alltoall_f32_labelled_text W max_tokens hidden_dim blocks threads =
      (MgpuProtocolCertified, mlir) /\
    manifest_has_gpu_settle_scope sc m = true /\
    manifest_has_gpu_settle_scope SettleCta m = true /\
    manifest_has_gpu_settle m = true /\
    manifest_has_exit_release m = true /\
    manifest_has_exit_acquire m = true.
Proof.
  intros W max_tokens hidden_dim blocks threads mlir manifest Heq.
  unfold moe_alltoall_f32_labelled in Heq.
  unfold moe_alltoall_f32_labelled_text, moe_alltoall_f32_print_module.
  destruct (moe_alltoall_f32_gateb W max_tokens hidden_dim blocks threads) eqn:Hg; [| discriminate].
  apply mgpu_labelled_triple_eq in Heq. destruct Heq as [<- <-].
  pose proof (moe_alltoall_f32_manifest_complete W max_tokens hidden_dim blocks threads Hg) as Hcomp.
  cbn zeta in *. destruct Hcomp as [H1 [H2 [H3 [H4 H5]]]].
  repeat split; try reflexivity; assumption.
Qed.

(** ** 9. Raw-Local Sync-Hygiene Verification ([MsRawLocal] Contains Zero Sync Ops) *)

Theorem hopper_tma_twoshot_allreduce_f32_body_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (hopper_tma_twoshot_allreduce_f32_body_stmts 2 128 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hopper_tma_twoshot_allreduce_f32_body_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (hopper_tma_twoshot_allreduce_f32_body_stmts 4 256 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_body_raw_sync_free_w2 :
  mlir_stmts_raw_sync_freeb (hopper_wgmma_gemm_reducescatter_bf16_body_stmts 2 128 64 16) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem hopper_wgmma_gemm_reducescatter_bf16_body_raw_sync_free_w4 :
  mlir_stmts_raw_sync_freeb (hopper_wgmma_gemm_reducescatter_bf16_body_stmts 4 256 64 32) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_bf16_body_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_bf16_body_stmts 2 128 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_bf16_body_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_bf16_body_stmts 4 256 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_f16_body_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_f16_body_stmts 2 128 1 1024%Z) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem twoshot_allreduce_f16_body_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (twoshot_allreduce_f16_body_stmts 4 256 4 1024%Z) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tree_allreduce_f32_body_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (tree_allreduce_f32_body_stmts 2 128 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem tree_allreduce_f32_body_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (tree_allreduce_f32_body_stmts 4 256 4) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem moe_alltoall_f32_body_raw_sync_free_w2_b1 :
  mlir_stmts_raw_sync_freeb (moe_alltoall_f32_body_stmts 2 32 16 1) = true.
Proof. vm_compute. reflexivity. Qed.

Theorem moe_alltoall_f32_body_raw_sync_free_w4_b4 :
  mlir_stmts_raw_sync_freeb (moe_alltoall_f32_body_stmts 4 64 32 4) = true.
Proof. vm_compute. reflexivity. Qed.
