(** * Atomics / Hopper TMA-Reduce, 2..16-CTA Cluster DSMEM & DRF-RA Scoped Sync Printer

    Emits verified MLIR/inline-PTX kernels for:
    1. Phase-separated global atomics ([atom.global.{add,min,max}.{s32,u32,f32}],
       [sm_80] & [sm_90a]);
    2. Hopper TMA Reduce
       ([fence.proxy.async.shared::cta] +
        [cp.reduce.async.bulk.tensor.1d.global.shared::cta.{add,min,max}.tile.bulk_group] +
        [cp.async.bulk.commit_group] + [cp.async.bulk.wait_group 0], [sm_90a] only);
    3. 2..16-CTA Hopper Cluster DSMEM ring exchange and tree reduction
       ([mapa.shared::cluster.u32] + [ld.shared::cluster.u32] +
        [barrier.cluster.{arrive,wait}.aligned] + [CLUSTER_EXIT] bracket, [sm_90a] only);
    4. DRF-RA Scoped Sync ([st.release] / [ld.acquire] / [fence.acq_rel] at
       [cta], [cluster], [gpu], [sys] scopes; refuses [.cluster] on [sm_80]).

    Soundness certificates live in [Kcert.Core.AtomicsClusterSyncEmission]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import AtomicReduction ScopedAcquireRelease.
From Kcert.Spec.target Require Import Capabilities PtxAtomics PtxClusterDsmem PtxScopedSync.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Phase-separated [atom.global.{add,min,max}] kernel *)

Definition parse_atomic_op (s : string) : option atomic_op :=
  if String.eqb s "add.s32" || String.eqb s "add_i32" then Some AtomAddI32
  else if String.eqb s "min.s32" || String.eqb s "min_i32" then Some AtomMinI32
  else if String.eqb s "max.s32" || String.eqb s "max_i32" then Some AtomMaxI32
  else if String.eqb s "add.u32" || String.eqb s "add_u32" then Some AtomAddU32
  else if String.eqb s "min.u32" || String.eqb s "min_u32" then Some AtomMinU32
  else if String.eqb s "max.u32" || String.eqb s "max_u32" then Some AtomMaxU32
  else if String.eqb s "add.f32" || String.eqb s "add_f32" then Some AtomAddF32
  else None.

Definition ptx_atomic_op_mnemonic (op : atomic_op) : option (string * string * string) :=
  match op with
  | AtomAddI32 => Some ("atom.global.add.s32", "i32", "r")
  | AtomMinI32 => Some ("atom.global.min.s32", "i32", "r")
  | AtomMaxI32 => Some ("atom.global.max.s32", "i32", "r")
  | AtomAddU32 => Some ("atom.global.add.u32", "i32", "r")
  | AtomMinU32 => Some ("atom.global.min.u32", "i32", "r")
  | AtomMaxU32 => Some ("atom.global.max.u32", "i32", "r")
  | AtomAddF32 => Some ("atom.global.add.f32", "f32", "f")
  | AtomCasI32 => None
  end.

Definition atomic_reduce_params_okb (arch entry : string) (op : atomic_op)
    (n_elems out_len block : nat) : bool :=
  ptx_atom_arch_supportedb arch &&
  atomic_op_is_reduction op &&
  normalized_symbol entry &&
  Nat.ltb 0 n_elems &&
  Nat.ltb 0 out_len &&
  Nat.ltb 0 block && Nat.leb block 1024.

(** Emits a phase-separated global atomic scatter-reduce kernel:
    - [indices]: [memref<n_elems x i32>] (each index in [[0 .. out_len - 1]])
    - [vals]: [memref<n_elems x T>]
    - [out]: [memref<out_len x T>] (active reduction region). *)
Definition print_atomic_reduce_kernel (arch entry : string) (op : atomic_op)
    (n_elems out_len block : nat) : option string :=
  if negb (atomic_reduce_params_okb arch entry op n_elems out_len block) then None
  else
    match ptx_atomic_op_mnemonic op with
    | None => None
    | Some (mnem, mlir_ty, reg_c) =>
        let ne_s := normalized_natural n_elems in
        let ol_s := normalized_natural out_len in
        let b_s := normalized_natural block in
        let ty_idx := "memref<" ++ ne_s ++ "xi32>" in
        let ty_val := "memref<" ++ ne_s ++ "x" ++ mlir_ty ++ ">" in
        let ty_out := "memref<" ++ ol_s ++ "x" ++ mlir_ty ++ ">" in
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%indices: " ++ ty_idx ++ ", %vals: " ++ ty_val ++ ", %out: " ++ ty_out ++
          ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %bid = gpu.block_id x" ++ normalized_newline ++
          "      %bdim = gpu.block_dim x" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
          "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
          "      %cNE = arith.constant " ++ ne_s ++ " : index" ++ normalized_newline ++
          "      %inb = arith.cmpi ult, %gid, %cNE : index" ++ normalized_newline ++
          "      scf.if %inb {" ++ normalized_newline ++
          "        %raw_idx = memref.load %indices[%gid] : " ++ ty_idx ++ normalized_newline ++
          "        %c0_i32 = arith.constant 0 : i32" ++ normalized_newline ++
          "        %cOL_i32 = arith.constant " ++ ol_s ++ " : i32" ++ normalized_newline ++
          "        %ge0 = arith.cmpi sge, %raw_idx, %c0_i32 : i32" ++ normalized_newline ++
          "        %ltM = arith.cmpi slt, %raw_idx, %cOL_i32 : i32" ++ normalized_newline ++
          "        %ok = arith.andi %ge0, %ltM : i1" ++ normalized_newline ++
          "        scf.if %ok {" ++ normalized_newline ++
          "          %val = memref.load %vals[%gid] : " ++ ty_val ++ normalized_newline ++
          "          %obp = memref.extract_aligned_pointer_as_index %out : " ++ ty_out ++ " -> index" ++ normalized_newline ++
          "          %obi = arith.index_cast %obp : index to i64" ++ normalized_newline ++
          "          %oi64 = arith.extui %raw_idx : i32 to i64" ++ normalized_newline ++
          "          %c4 = arith.constant 4 : i64" ++ normalized_newline ++
          "          %boff = arith.muli %oi64, %c4 : i64" ++ normalized_newline ++
          "          %addr = arith.addi %obi, %boff : i64" ++ normalized_newline ++
          "          %old = llvm.inline_asm has_side_effects """ ++ mnem ++
            " $0, [$1], $2;"", ""=" ++ reg_c ++ ",l," ++ reg_c ++ ",~{memory}"" %addr, %val : (i64, " ++
            mlir_ty ++ ") -> " ++ mlir_ty ++ normalized_newline ++
          "        }" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** ** 2. Hopper TMA Reduce ([cp.reduce.async.bulk.tensor], [sm_90a] only) *)

Definition ptx_tma_reduce_op_info (op : atomic_op) : option (string * string) :=
  match op with
  | AtomAddI32 | AtomAddU32 => Some ("add", "i32")
  | AtomAddF32 => Some ("add", "f32")
  | AtomMinI32 | AtomMinU32 => Some ("min", "i32")
  | AtomMaxI32 | AtomMaxU32 => Some ("max", "i32")
  | AtomCasI32 => None
  end.

Definition tma_reduce_params_okb (caps : target_capabilities) (arch entry : string)
    (op : atomic_op) (box_d0 : nat) : bool :=
  ptx_tma_reduce_cap_okb caps arch &&
  ptx_tma_reduce_op_supportedb op &&
  normalized_symbol entry &&
  Nat.leb 4 box_d0 && Nat.leb box_d0 256 &&
  Nat.eqb (Nat.modulo (box_d0 * 4) 16) 0.

Definition print_tma_reduce_kernel (caps : target_capabilities) (arch entry : string)
    (op : atomic_op) (box_d0 : nat) : option string :=
  if negb (tma_reduce_params_okb caps arch entry op box_d0) then None
  else
    match ptx_tma_reduce_op_info op with
    | None => None
    | Some (op_s, mlir_ty) =>
        let bytes := (box_d0 * 4)%nat in
        let bd_s := normalized_natural box_d0 in
        let by_s := normalized_natural bytes in
        let ty_in := "memref<" ++ bd_s ++ "x" ++ mlir_ty ++ ">" in
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    llvm.mlir.global internal @ktma_red_smem() {addr_space = 3 : i32, alignment = 128 : i64} : !llvm.array<" ++ by_s ++ " x i8>" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%tile_in: " ++ ty_in ++ ", %tmap: memref<16xi64>" ++
          ") kernel attributes {known_block_size = array<i32: " ++ bd_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %tid64 = arith.index_cast %tid : index to i64" ++ normalized_newline ++
          "      %c4 = arith.constant 4 : i64" ++ normalized_newline ++
          "      %off = arith.muli %tid64, %c4 : i64" ++ normalized_newline ++
          "      %v = memref.load %tile_in[%tid] : " ++ ty_in ++ normalized_newline ++
          "      %sp = llvm.mlir.addressof @ktma_red_smem : !llvm.ptr<3>" ++ normalized_newline ++
          "      %dp = llvm.getelementptr %sp[%off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
          "      llvm.store %v, %dp {alignment = 4 : i64} : " ++ mlir_ty ++ ", !llvm.ptr<3>" ++ normalized_newline ++
          "      gpu.barrier" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""fence.proxy.async.shared::cta;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      %c0_idx = arith.constant 0 : index" ++ normalized_newline ++
          "      %is0 = arith.cmpi eq, %tid, %c0_idx : index" ++ normalized_newline ++
          "      scf.if %is0 {" ++ normalized_newline ++
          "        %saddr = llvm.ptrtoint %sp : !llvm.ptr<3> to i32" ++ normalized_newline ++
          "        %tidx = memref.extract_aligned_pointer_as_index %tmap : memref<16xi64> -> index" ++ normalized_newline ++
          "        %tptr = arith.index_cast %tidx : index to i64" ++ normalized_newline ++
          "        %coord0 = arith.constant 0 : i32" ++ normalized_newline ++
          "        llvm.inline_asm has_side_effects ""cp.reduce.async.bulk.tensor.1d.global.shared::cta." ++
            op_s ++ ".tile.bulk_group [$0, {$1}], [$2]; cp.async.bulk.commit_group; cp.async.bulk.wait_group 0;"", " ++
            """l,r,r,~{memory}"" %tptr, %coord0, %saddr : (i64, i32, i32) -> ()" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.barrier" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** ** 3. Hopper 2..16-CTA Cluster DSMEM ([mapa.shared::cluster] + [barrier.cluster], [sm_90a] only) *)

Inductive cluster_dsmem_mode : Type :=
| ClusterModeRing
| ClusterModeTreeReduce.

Definition parse_cluster_dsmem_mode (s : string) : option cluster_dsmem_mode :=
  if String.eqb s "ring" || String.eqb s "ring_exchange" then Some ClusterModeRing
  else if String.eqb s "tree" || String.eqb s "tree_reduce" then Some ClusterModeTreeReduce
  else None.

Definition cluster_size_pow2_ge2b (n : nat) : bool :=
  Nat.eqb n 2 || Nat.eqb n 4 || Nat.eqb n 8 || Nat.eqb n 16.

Definition cluster_dsmem_params_okb (caps : target_capabilities) (arch entry : string)
    (n_ctas : nat) : bool :=
  String.eqb arch "sm_90a" &&
  capability_selectedb capability_clusters caps "sm_90a" &&
  normalized_symbol entry &&
  cluster_size_pow2_ge2b n_ctas.

Definition cluster_log2_nat (n : nat) : nat :=
  if Nat.eqb n 2 then 1%nat
  else if Nat.eqb n 4 then 2%nat
  else if Nat.eqb n 8 then 3%nat
  else 4%nat.

Definition print_cluster_dsmem_kernel (caps : target_capabilities) (arch entry : string)
    (mode : cluster_dsmem_mode) (n_ctas : nat) : option string :=
  if negb (cluster_dsmem_params_okb caps arch entry n_ctas) then None
  else
    let n_s := normalized_natural n_ctas in
    let ty_in := "memref<" ++ n_s ++ "xi32>" in
    match mode with
    | ClusterModeRing =>
        let out_n := (n_ctas * n_ctas)%nat in
        let out_s := normalized_natural out_n in
        let ty_out := "memref<" ++ out_s ++ "xi32>" in
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    llvm.mlir.global internal @kcl_smem() {addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<16 x i8>" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%in_vals: " ++ ty_in ++ ", %out_ring: " ++ ty_out ++
          ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
          "      %is0 = arith.cmpi eq, %tid, %c0 : index" ++ normalized_newline ++
          "      %sp = llvm.mlir.addressof @kcl_smem : !llvm.ptr<3>" ++ normalized_newline ++
          "      %saddr = llvm.ptrtoint %sp : !llvm.ptr<3> to i32" ++ normalized_newline ++
          "      %rank = llvm.inline_asm ""mov.u32 $0, %cluster_ctarank;"", ""=r"" : () -> i32" ++ normalized_newline ++
          "      %rank_idx = arith.index_castui %rank : i32 to index" ++ normalized_newline ++
          "      scf.if %is0 {" ++ normalized_newline ++
          "        %myv = memref.load %in_vals[%rank_idx] : " ++ ty_in ++ normalized_newline ++
          "        llvm.store %myv, %sp {alignment = 4 : i64} : i32, !llvm.ptr<3>" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.barrier" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""barrier.cluster.arrive.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""barrier.cluster.wait.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
          "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
          "      %cN32 = arith.constant " ++ n_s ++ " : i32" ++ normalized_newline ++
          "      %row_base = arith.muli %rank_idx, %cN : index" ++ normalized_newline ++
          "      scf.for %step = %c0 to %cN step %c1 {" ++ normalized_newline ++
          "        scf.if %is0 {" ++ normalized_newline ++
          "          %step32 = arith.index_cast %step : index to i32" ++ normalized_newline ++
          "          %sum = arith.addi %rank, %step32 : i32" ++ normalized_newline ++
          "          %peer = arith.remui %sum, %cN32 : i32" ++ normalized_newline ++
          "          %rval = llvm.inline_asm has_side_effects ""{ .reg .u32 %kp; mapa.shared::cluster.u32 %kp, $1, $2; ld.shared::cluster.u32 $0, [%kp]; }"", ""=r,r,r,~{memory}"" %saddr, %peer : (i32, i32) -> i32" ++ normalized_newline ++
          "          %oidx = arith.addi %row_base, %step : index" ++ normalized_newline ++
          "          memref.store %rval, %out_ring[%oidx] : " ++ ty_out ++ normalized_newline ++
          "        }" ++ normalized_newline ++
          "        llvm.inline_asm has_side_effects ""barrier.cluster.arrive.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "        llvm.inline_asm has_side_effects ""barrier.cluster.wait.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    | ClusterModeTreeReduce =>
        let k := cluster_log2_nat n_ctas in
        let k_s := normalized_natural k in
        let sm_bytes := normalized_natural ((S k) * 4)%nat in
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    llvm.mlir.global internal @kcl_tree_smem() {addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<" ++ sm_bytes ++ " x i8>" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%partials: " ++ ty_in ++ ", %out_sum: memref<1xi32>" ++
          ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
          "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
          "      %cK = arith.constant " ++ k_s ++ " : index" ++ normalized_newline ++
          "      %c4_32 = arith.constant 4 : i32" ++ normalized_newline ++
          "      %c4_64 = arith.constant 4 : i64" ++ normalized_newline ++
          "      %is0 = arith.cmpi eq, %tid, %c0 : index" ++ normalized_newline ++
          "      %sp = llvm.mlir.addressof @kcl_tree_smem : !llvm.ptr<3>" ++ normalized_newline ++
          "      %saddr = llvm.ptrtoint %sp : !llvm.ptr<3> to i32" ++ normalized_newline ++
          "      %rank = llvm.inline_asm ""mov.u32 $0, %cluster_ctarank;"", ""=r"" : () -> i32" ++ normalized_newline ++
          "      %rank_idx = arith.index_castui %rank : i32 to index" ++ normalized_newline ++
          "      scf.if %is0 {" ++ normalized_newline ++
          "        %myv = memref.load %partials[%rank_idx] : " ++ ty_in ++ normalized_newline ++
          "        llvm.store %myv, %sp {alignment = 4 : i64} : i32, !llvm.ptr<3>" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.barrier" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""barrier.cluster.arrive.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      llvm.inline_asm has_side_effects ""barrier.cluster.wait.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      scf.for %s = %c0 to %cK step %c1 {" ++ normalized_newline ++
          "        scf.if %is0 {" ++ normalized_newline ++
          "          %s32 = arith.index_cast %s : index to i32" ++ normalized_newline ++
          "          %c1_32 = arith.constant 1 : i32" ++ normalized_newline ++
          "          %stride = arith.shli %c1_32, %s32 : i32" ++ normalized_newline ++
          "          %peer = arith.xori %rank, %stride : i32" ++ normalized_newline ++
          "          %src_off32 = arith.muli %s32, %c4_32 : i32" ++ normalized_newline ++
          "          %src_saddr = arith.addi %saddr, %src_off32 : i32" ++ normalized_newline ++
          "          %s64 = arith.index_cast %s : index to i64" ++ normalized_newline ++
          "          %src_off64 = arith.muli %s64, %c4_64 : i64" ++ normalized_newline ++
          "          %lp = llvm.getelementptr %sp[%src_off64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
          "          %lval = llvm.load %lp {alignment = 4 : i64} : !llvm.ptr<3> -> i32" ++ normalized_newline ++
          "          %rval = llvm.inline_asm has_side_effects ""{ .reg .u32 %kp; mapa.shared::cluster.u32 %kp, $1, $2; ld.shared::cluster.u32 $0, [%kp]; }"", ""=r,r,r,~{memory}"" %src_saddr, %peer : (i32, i32) -> i32" ++ normalized_newline ++
          "          %acc = arith.addi %lval, %rval : i32" ++ normalized_newline ++
          "          %s1 = arith.addi %s, %c1 : index" ++ normalized_newline ++
          "          %s1_64 = arith.index_cast %s1 : index to i64" ++ normalized_newline ++
          "          %dst_off64 = arith.muli %s1_64, %c4_64 : i64" ++ normalized_newline ++
          "          %dp = llvm.getelementptr %sp[%dst_off64] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
          "          llvm.store %acc, %dp {alignment = 4 : i64} : i32, !llvm.ptr<3>" ++ normalized_newline ++
          "        }" ++ normalized_newline ++
          "        llvm.inline_asm has_side_effects ""barrier.cluster.arrive.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "        llvm.inline_asm has_side_effects ""barrier.cluster.wait.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      %c0_32 = arith.constant 0 : i32" ++ normalized_newline ++
          "      %is_cta0 = arith.cmpi eq, %rank, %c0_32 : i32" ++ normalized_newline ++
          "      %write0 = arith.andi %is0, %is_cta0 : i1" ++ normalized_newline ++
          "      scf.if %write0 {" ++ normalized_newline ++
          "        %k64 = arith.constant " ++ k_s ++ " : i64" ++ normalized_newline ++
          "        %foff = arith.muli %k64, %c4_64 : i64" ++ normalized_newline ++
          "        %fp = llvm.getelementptr %sp[%foff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
          "        %final = llvm.load %fp {alignment = 4 : i64} : !llvm.ptr<3> -> i32" ++ normalized_newline ++
          "        memref.store %final, %out_sum[%c0] : memref<1xi32>" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** ** 4. DRF-RA Scoped Sync ([st.release] / [ld.acquire] / [fence.acq_rel], refuses [.cluster] on [sm_80]) *)

Inductive scoped_sync_style : Type :=
| SyncDirectRelAcq
| SyncFenceAcqRel.

Definition parse_sync_scope (s : string) : option sync_scope :=
  if String.eqb s "cta" || String.eqb s ".cta" then Some ScopedAcquireRelease.ScopeCta
  else if String.eqb s "cluster" || String.eqb s ".cluster" then Some ScopedAcquireRelease.ScopeCluster
  else if String.eqb s "gpu" || String.eqb s ".gpu" then Some ScopedAcquireRelease.ScopeGpu
  else if String.eqb s "sys" || String.eqb s ".sys" then Some ScopedAcquireRelease.ScopeSys
  else None.

Definition parse_sync_style (s : string) : option scoped_sync_style :=
  if String.eqb s "direct" || String.eqb s "rel_acq" then Some SyncDirectRelAcq
  else if String.eqb s "fence" || String.eqb s "fence_acq_rel" then Some SyncFenceAcqRel
  else None.

Definition scoped_sync_params_okb (caps : target_capabilities) (arch entry : string)
    (sc : sync_scope) (n_words : nat) : bool :=
  ptx_scope_supportedb caps arch sc &&
  normalized_symbol entry &&
  Nat.ltb 0 n_words && Nat.leb n_words 256.

(** Emits a DRF-RA message-passing kernel at scope [sc]:
    - For [ScopeCta]: 1 CTA of 64 threads (warp 0 tid 0 = producer, warp 1 tid 32 = consumer).
    - For [ScopeCluster] / [ScopeGpu] / [ScopeSys]: 2 CTAs of 32 threads (CTA 0 tid 0 = producer, CTA 1 tid 0 = consumer).
    Arguments: [%payload_in], [%mailbox], [%flag], [%payload_out]. *)
Definition print_scoped_sync_kernel (caps : target_capabilities) (arch entry : string)
    (sc : sync_scope) (style : scoped_sync_style) (n_words : nat) : option string :=
  if negb (scoped_sync_params_okb caps arch entry sc n_words) then None
  else
    let nw_s := normalized_natural n_words in
    let ty_p := "memref<" ++ nw_s ++ "xi32>" in
    let sc_s := ptx_scope_suffix sc in
    let blk_s := match sc with ScopedAcquireRelease.ScopeCta => "64" | _ => "32" end in
    let prod_cond :=
      match sc with
      | ScopedAcquireRelease.ScopeCta =>
          "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
          "      %c32 = arith.constant 32 : index" ++ normalized_newline ++
          "      %is_prod = arith.cmpi eq, %tid, %c0 : index" ++ normalized_newline ++
          "      %is_cons = arith.cmpi eq, %tid, %c32 : index" ++ normalized_newline
      | _ =>
          "      %bid = gpu.block_id x" ++ normalized_newline ++
          "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
          "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
          "      %is_t0 = arith.cmpi eq, %tid, %c0 : index" ++ normalized_newline ++
          "      %is_b0 = arith.cmpi eq, %bid, %c0 : index" ++ normalized_newline ++
          "      %is_b1 = arith.cmpi eq, %bid, %c1 : index" ++ normalized_newline ++
          "      %is_prod = arith.andi %is_b0, %is_t0 : i1" ++ normalized_newline ++
          "      %is_cons = arith.andi %is_b1, %is_t0 : i1" ++ normalized_newline
      end in
    let release_asm :=
      match style with
      | SyncDirectRelAcq =>
          "        llvm.inline_asm has_side_effects ""st.release." ++ sc_s ++
            ".global.u32 [$0], $1;"", ""l,r,~{memory}"" %faddr, %c1_i32 : (i64, i32) -> ()" ++ normalized_newline
      | SyncFenceAcqRel =>
          "        llvm.inline_asm has_side_effects ""fence.acq_rel." ++ sc_s ++
            "; st.relaxed." ++ sc_s ++ ".global.u32 [$0], $1;"", ""l,r,~{memory}"" %faddr, %c1_i32 : (i64, i32) -> ()" ++ normalized_newline
      end in
    let acquire_asm :=
      match style with
      | SyncDirectRelAcq =>
          "        llvm.inline_asm has_side_effects ""{ .reg .u32 %kf; .reg .pred %kp; KSYNC_W: ld.acquire." ++ sc_s ++
            ".global.u32 %kf, [$0]; setp.eq.u32 %kp, %kf, 0; @%kp bra KSYNC_W; }"", ""l,~{memory}"" %faddr : (i64) -> ()" ++ normalized_newline
      | SyncFenceAcqRel =>
          "        llvm.inline_asm has_side_effects ""{ .reg .u32 %kf; .reg .pred %kp; KSYNC_W: ld.relaxed." ++ sc_s ++
            ".global.u32 %kf, [$0]; setp.eq.u32 %kp, %kf, 0; @%kp bra KSYNC_W; fence.acq_rel." ++ sc_s ++
            "; }"", ""l,~{memory}"" %faddr : (i64) -> ()" ++ normalized_newline
      end in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%payload_in: " ++ ty_p ++ ", %mailbox: " ++ ty_p ++ ", %flag: memref<1xi32>, %payload_out: " ++ ty_p ++
      ") kernel attributes {known_block_size = array<i32: " ++ blk_s ++ ", 1, 1>} {" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      prod_cond ++
      "      %fidx = memref.extract_aligned_pointer_as_index %flag : memref<1xi32> -> index" ++ normalized_newline ++
      "      %faddr = arith.index_cast %fidx : index to i64" ++ normalized_newline ++
      "      %c0_lp = arith.constant 0 : index" ++ normalized_newline ++
      "      %c1_lp = arith.constant 1 : index" ++ normalized_newline ++
      "      %cNW = arith.constant " ++ nw_s ++ " : index" ++ normalized_newline ++
      "      scf.if %is_prod {" ++ normalized_newline ++
      "        scf.for %i = %c0_lp to %cNW step %c1_lp {" ++ normalized_newline ++
      "          %v = memref.load %payload_in[%i] : " ++ ty_p ++ normalized_newline ++
      "          memref.store %v, %mailbox[%i] : " ++ ty_p ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "        %c1_i32 = arith.constant 1 : i32" ++ normalized_newline ++
      release_asm ++
      "      }" ++ normalized_newline ++
      "      scf.if %is_cons {" ++ normalized_newline ++
      acquire_asm ++
      "        scf.for %i = %c0_lp to %cNW step %c1_lp {" ++ normalized_newline ++
      "          %v = memref.load %mailbox[%i] : " ++ ty_p ++ normalized_newline ++
      "          memref.store %v, %payload_out[%i] : " ++ ty_p ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).
