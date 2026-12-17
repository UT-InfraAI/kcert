(** * General S-Stage [cp.async] Ring Pipeline & Warp Vote/Compaction Printer (sm_80 & sm_90a)

    1. Multi-stage ([S >= 2]) [cp.async.{ca,cg}.shared.global] ring pipeline with
       hardware [src-size] zero-fill tail handling, [cp.async.commit_group],
       [cp.async.wait_group (S - 2)], [bar.sync], and epilogue drain
       ([cp.async.wait_group 0] + [bar.sync]).
    2. Warp stream compaction via [vote.sync.ballot.b32] + [%lanemask_lt] +
       [and.b32] + [popc.b32].

    Certified in [Kcert.Core.CpAsyncVoteEmission] via
    [CpAsyncTileProtocol.cp_async_ring_program_conforms] and
    [WarpVoteTheory.warp_stream_compaction_bijective]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import PtxCpAsyncTile PtxWarpVote.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition cp_async_vote_arch_okb (arch : string) : bool :=
  String.eqb arch "sm_80" || String.eqb arch "sm_90a".

Definition cp_async_cop_str (cop : cp_async_cache_op) : string :=
  match cop with
  | CpAsyncCA => "ca"
  | CpAsyncCG => "cg"
  end.

Definition parse_cp_async_cop (s : string) : option cp_async_cache_op :=
  if String.eqb s "ca" || String.eqb s "cp.async.ca" then Some CpAsyncCA
  else if String.eqb s "cg" || String.eqb s "cp.async.cg" then Some CpAsyncCG
  else None.

(** ** 1. General [S >= 2] [cp.async] ring pipeline with [src-size] zero-fill tail *)

Definition cp_async_ring_params_okb (arch entry : string)
    (stages n_tiles chunks_per_tile g_len_bytes : nat) : bool :=
  cp_async_vote_arch_okb arch &&
  normalized_symbol entry &&
  Nat.leb 2 stages && Nat.leb stages 8 &&
  Nat.ltb 0 n_tiles &&
  Nat.ltb 0 chunks_per_tile && Nat.leb chunks_per_tile 32 &&
  Nat.leb g_len_bytes (n_tiles * (chunks_per_tile * 16)).

Definition print_cp_async_prefetch_block (cop : cp_async_cache_op)
    (indent tag tile_idx_ssa stage_ssa : string)
    (tile_bytes chunks_per_tile g_len_bytes : nat) : string :=
  let tb_s := normalized_natural tile_bytes in
  let nc_s := normalized_natural chunks_per_tile in
  let gl_s := normalized_natural g_len_bytes in
  let cop_s := cp_async_cop_str cop in
  indent ++ "%" ++ tag ++ "_nc = arith.constant " ++ nc_s ++ " : index" ++ normalized_newline ++
  indent ++ "%" ++ tag ++ "_iscp = arith.cmpi ult, %tid, %" ++ tag ++ "_nc : index" ++ normalized_newline ++
  indent ++ "scf.if %" ++ tag ++ "_iscp {" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_tb64 = arith.constant " ++ tb_s ++ " : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_tb32 = arith.constant " ++ tb_s ++ " : i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_c16_64 = arith.constant 16 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_c16_32 = arith.constant 16 : i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_t64 = arith.index_cast " ++ tile_idx_ssa ++ " : index to i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_s32 = arith.index_cast " ++ stage_ssa ++ " : index to i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_tbase = arith.muli %" ++ tag ++ "_t64, %" ++ tag ++ "_tb64 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_coff = arith.muli %tid64, %" ++ tag ++ "_c16_64 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_soff = arith.addi %" ++ tag ++ "_tbase, %" ++ tag ++ "_coff : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_gl = arith.constant " ++ gl_s ++ " : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_in = arith.cmpi slt, %" ++ tag ++ "_soff, %" ++ tag ++ "_gl : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_diff = arith.subi %" ++ tag ++ "_gl, %" ++ tag ++ "_soff : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_c0 = arith.constant 0 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_rem = arith.select %" ++ tag ++ "_in, %" ++ tag ++ "_diff, %" ++ tag ++ "_c0 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_lt16 = arith.cmpi slt, %" ++ tag ++ "_rem, %" ++ tag ++ "_c16_64 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_srcsz64 = arith.select %" ++ tag ++ "_lt16, %" ++ tag ++ "_rem, %" ++ tag ++ "_c16_64 : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_srcsz = arith.trunci %" ++ tag ++ "_srcsz64 : i64 to i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_gaddr_raw = arith.addi %gbase, %" ++ tag ++ "_soff : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_gaddr = arith.select %" ++ tag ++ "_in, %" ++ tag ++ "_gaddr_raw, %gbase : i64" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_sbase_off = arith.muli %" ++ tag ++ "_s32, %" ++ tag ++ "_tb32 : i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_scoff = arith.muli %tid32, %" ++ tag ++ "_c16_32 : i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_srel = arith.addi %" ++ tag ++ "_sbase_off, %" ++ tag ++ "_scoff : i32" ++ normalized_newline ++
  indent ++ "  %" ++ tag ++ "_saddr = arith.addi %sbase32, %" ++ tag ++ "_srel : i32" ++ normalized_newline ++
  indent ++ "  llvm.inline_asm has_side_effects ""cp.async." ++ cop_s ++
    ".shared.global [$0], [$1], 16, $2;"", ""r,l,r,~{memory}"" %" ++ tag ++ "_saddr, %" ++
    tag ++ "_gaddr, %" ++ tag ++ "_srcsz : (i32, i64, i32) -> ()" ++ normalized_newline ++
  indent ++ "}" ++ normalized_newline ++
  indent ++ "llvm.inline_asm has_side_effects ""cp.async.commit_group;"", ""~{memory}"" : () -> ()" ++ normalized_newline.

Fixpoint print_cp_async_prologue (cop : cp_async_cache_op)
    (stages n_tiles tile_bytes chunks_per_tile g_len_bytes : nat)
    (ts : list nat) : string :=
  match ts with
  | [] => ""
  | t :: rest =>
      let tag := "pro" ++ normalized_natural t in
      let t_s := normalized_natural t in
      let st_s := normalized_natural (Nat.modulo t stages) in
      let pref :=
        if Nat.ltb t n_tiles then
          "      %" ++ tag ++ "_ti = arith.constant " ++ t_s ++ " : index" ++ normalized_newline ++
          "      %" ++ tag ++ "_si = arith.constant " ++ st_s ++ " : index" ++ normalized_newline ++
          print_cp_async_prefetch_block cop "      " tag ("%" ++ tag ++ "_ti") ("%" ++ tag ++ "_si")
            tile_bytes chunks_per_tile g_len_bytes
        else
          "      llvm.inline_asm has_side_effects ""cp.async.commit_group;"", ""~{memory}"" : () -> ()" ++ normalized_newline
      in
      pref ++ print_cp_async_prologue cop stages n_tiles tile_bytes chunks_per_tile g_len_bytes rest
  end.

Definition print_cp_async_ring_kernel (arch entry : string)
    (cop : cp_async_cache_op) (stages n_tiles chunks_per_tile g_len_bytes : nat)
    : option string :=
  if negb (cp_async_ring_params_okb arch entry stages n_tiles chunks_per_tile g_len_bytes) then None
  else
    let tile_bytes := (chunks_per_tile * 16)%nat in
    let tile_words := (chunks_per_tile * 4)%nat in
    let total_words := (n_tiles * tile_words)%nat in
    let smem_bytes := (stages * tile_bytes)%nat in
    let wait_n := (stages - 2)%nat in
    let tw_s := normalized_natural tile_words in
    let tot_s := normalized_natural total_words in
    let sm_s := normalized_natural smem_bytes in
    let nt_s := normalized_natural n_tiles in
    let st_s := normalized_natural stages in
    let sm1_s := normalized_natural (stages - 1)%nat in
    let wn_s := normalized_natural wait_n in
    let tb_s := normalized_natural tile_bytes in
    let ty := "memref<" ++ tot_s ++ "xi32>" in
    let prologue :=
      print_cp_async_prologue cop stages n_tiles tile_bytes chunks_per_tile g_len_bytes
        (seq 0 (stages - 1)%nat) in
    let steady_prefetch :=
      print_cp_async_prefetch_block cop "          " "pf" "%pf_t" "%pf_s"
        tile_bytes chunks_per_tile g_len_bytes in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    llvm.mlir.global internal @kcp_ring_smem() {addr_space = 3 : i32, alignment = 16 : i64} : !llvm.array<" ++ sm_s ++ " x i8>" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++ "(%src: " ++ ty ++ ", %dst: " ++ ty ++
      ") kernel attributes {known_block_size = array<i32: " ++ tw_s ++ ", 1, 1>} {" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      "      %tid32 = arith.index_cast %tid : index to i32" ++ normalized_newline ++
      "      %tid64 = arith.index_cast %tid : index to i64" ++ normalized_newline ++
      "      %gidx = memref.extract_aligned_pointer_as_index %src : " ++ ty ++ " -> index" ++ normalized_newline ++
      "      %gbase = arith.index_cast %gidx : index to i64" ++ normalized_newline ++
      "      %sbase_p = llvm.mlir.addressof @kcp_ring_smem : !llvm.ptr<3>" ++ normalized_newline ++
      "      %sbase32 = llvm.ptrtoint %sbase_p : !llvm.ptr<3> to i32" ++ normalized_newline ++
      prologue ++
      "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %cNT = arith.constant " ++ nt_s ++ " : index" ++ normalized_newline ++
      "      %cS = arith.constant " ++ st_s ++ " : index" ++ normalized_newline ++
      "      %cSm1 = arith.constant " ++ sm1_s ++ " : index" ++ normalized_newline ++
      "      %cTW = arith.constant " ++ tw_s ++ " : index" ++ normalized_newline ++
      "      %cTB64 = arith.constant " ++ tb_s ++ " : i64" ++ normalized_newline ++
      "      %c4_64 = arith.constant 4 : i64" ++ normalized_newline ++
      "      scf.for %k = %c0 to %cNT step %c1 {" ++ normalized_newline ++
      "        llvm.inline_asm has_side_effects ""cp.async.wait_group " ++ wn_s ++ ";"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        gpu.barrier" ++ normalized_newline ++
      "        %cur_s = arith.remui %k, %cS : index" ++ normalized_newline ++
      "        %cur_s64 = arith.index_cast %cur_s : index to i64" ++ normalized_newline ++
      "        %s_off = arith.muli %cur_s64, %cTB64 : i64" ++ normalized_newline ++
      "        %w_off = arith.muli %tid64, %c4_64 : i64" ++ normalized_newline ++
      "        %b_off = arith.addi %s_off, %w_off : i64" ++ normalized_newline ++
      "        %sp = llvm.getelementptr %sbase_p[%b_off] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
      "        %val = llvm.load %sp {alignment = 4 : i64} : !llvm.ptr<3> -> i32" ++ normalized_newline ++
      "        %out_base = arith.muli %k, %cTW : index" ++ normalized_newline ++
      "        %out_idx = arith.addi %out_base, %tid : index" ++ normalized_newline ++
      "        memref.store %val, %dst[%out_idx] : " ++ ty ++ normalized_newline ++
      "        gpu.barrier" ++ normalized_newline ++
      "        %pf_t = arith.addi %k, %cSm1 : index" ++ normalized_newline ++
      "        %has_pf = arith.cmpi ult, %pf_t, %cNT : index" ++ normalized_newline ++
      "        scf.if %has_pf {" ++ normalized_newline ++
      "          %pf_s = arith.remui %pf_t, %cS : index" ++ normalized_newline ++
      steady_prefetch ++
      "        } else {" ++ normalized_newline ++
      "          llvm.inline_asm has_side_effects ""cp.async.commit_group;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      llvm.inline_asm has_side_effects ""cp.async.wait_group 0;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "      gpu.barrier" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 2. Warp stream compaction kernel ([vote.sync.ballot.b32] + [%lanemask_lt] + [popc.b32]) *)

Definition warp_compact_params_okb (arch entry : string) (n_warps : nat) : bool :=
  cp_async_vote_arch_okb arch &&
  normalized_symbol entry &&
  Nat.ltb 0 n_warps.

Definition print_warp_compact_kernel (arch entry : string) (n_warps : nat)
    : option string :=
  if negb (warp_compact_params_okb arch entry n_warps) then None
  else
    let total := (n_warps * 32)%nat in
    let tot_s := normalized_natural total in
    let nw_s := normalized_natural n_warps in
    let ty_el := "memref<" ++ tot_s ++ "xi32>" in
    let ty_cnt := "memref<" ++ nw_s ++ "xi32>" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%preds: " ++ ty_el ++ ", %vals: " ++ ty_el ++
      ", %out_vals: " ++ ty_el ++ ", %out_counts: " ++ ty_cnt ++
      ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %lane = gpu.thread_id x" ++ normalized_newline ++
      "      %c32 = arith.constant 32 : index" ++ normalized_newline ++
      "      %wbase = arith.muli %bid, %c32 : index" ++ normalized_newline ++
      "      %gid = arith.addi %wbase, %lane : index" ++ normalized_newline ++
      "      %p = memref.load %preds[%gid] : " ++ ty_el ++ normalized_newline ++
      "      %v = memref.load %vals[%gid] : " ++ ty_el ++ normalized_newline ++
      "      %vote_pair = llvm.inline_asm has_side_effects ""{ .reg .pred %p_in; setp.ne.u32 %p_in, $2, 0; vote.sync.ballot.b32 $0, %p_in, 0xffffffff; mov.u32 $1, %lanemask_lt; }"", ""=r,=r,r"" %p : (i32) -> !llvm.struct<(i32, i32)>" ++ normalized_newline ++
      "      %ballot = llvm.extractvalue %vote_pair[0] : !llvm.struct<(i32, i32)>" ++ normalized_newline ++
      "      %lmlt = llvm.extractvalue %vote_pair[1] : !llvm.struct<(i32, i32)>" ++ normalized_newline ++
      "      %masked = arith.andi %ballot, %lmlt : i32" ++ normalized_newline ++
      "      %slot32 = llvm.inline_asm ""popc.b32 $0, $1;"", ""=r,r"" %masked : (i32) -> i32" ++ normalized_newline ++
      "      %cnt32 = llvm.inline_asm ""popc.b32 $0, $1;"", ""=r,r"" %ballot : (i32) -> i32" ++ normalized_newline ++
      "      %c0_i32 = arith.constant 0 : i32" ++ normalized_newline ++
      "      %active = arith.cmpi ne, %p, %c0_i32 : i32" ++ normalized_newline ++
      "      scf.if %active {" ++ normalized_newline ++
      "        %slot = arith.index_castui %slot32 : i32 to index" ++ normalized_newline ++
      "        %dst_idx = arith.addi %wbase, %slot : index" ++ normalized_newline ++
      "        memref.store %v, %out_vals[%dst_idx] : " ++ ty_el ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      %c0_idx = arith.constant 0 : index" ++ normalized_newline ++
      "      %is_lane0 = arith.cmpi eq, %lane, %c0_idx : index" ++ normalized_newline ++
      "      scf.if %is_lane0 {" ++ normalized_newline ++
      "        memref.store %cnt32, %out_counts[%bid] : " ++ ty_cnt ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).
