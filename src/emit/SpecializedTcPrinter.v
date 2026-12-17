(** * Specialized Tensor Core Printer: INT8, INT4, 2:4 Sparse & FP64 DMMA

    Emits verified MLIR/inline-PTX kernels for:
    1. INT8 Ampere MMA ([mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32],
       [sm_80] & [sm_90a]) and Hopper WGMMA
       ([wgmma.mma_async.sync.aligned.m64n16k32.s32.{s8,u8}.{s8,u8}], [sm_90a] only);
    2. INT4 Ampere MMA ([mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32],
       [sm_80] & [sm_90a]);
    3. 2:4 Structured Sparse MMA
       ([mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32] on [sm_80],
        [mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32] on [sm_90a]);
    4. FP64 DMMA ([mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64], [sm_80] & [sm_90a]).

    Soundness certificates live in [Kcert.Core.SpecializedTcEmission]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.target Require Import Capabilities MmaInt8Numerics MmaSparseAndInt4 MmaFp64AndAts.
From Kcert.Analyses.ordered_gemm Require Import Int8MmaTiling.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Definition tc_arch_supportedb (arch : string) : bool :=
  String.eqb arch "sm_80" || String.eqb arch "sm_90a".

Definition int8_sign_str (s : int8_sign) : string :=
  match s with Int8Signed => "s8" | Int8Unsigned => "u8" end.

Definition parse_int8_sign (s : string) : option int8_sign :=
  if String.eqb s "s8" || String.eqb s "signed" then Some Int8Signed
  else if String.eqb s "u8" || String.eqb s "unsigned" then Some Int8Unsigned
  else None.

Definition int4_sign_str (s : int4_sign) : string :=
  match s with Int4Signed => "s4" | Int4Unsigned => "u4" end.

Definition parse_int4_sign (s : string) : option int4_sign :=
  if String.eqb s "s4" || String.eqb s "signed" then Some Int4Signed
  else if String.eqb s "u4" || String.eqb s "unsigned" then Some Int4Unsigned
  else None.

(** ** 1. INT8 Ampere MMA ([mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32]) *)

Definition int8_mma_params_okb (arch entry : string) (sa sb : int8_sign)
    (M N K acc0_bound : Z) : bool :=
  tc_arch_supportedb arch &&
  normalized_symbol entry &&
  int8_mma_tile_guard_ok sa sb M N K acc0_bound &&
  Z.ltb 0 K &&
  Z.leb M 65536 && Z.leb N 65536 && Z.leb K 65536.

(** Emits a tiled INT8 MMA GEMM kernel:
    - [A]: packed 4x i8 per i32, row-major [M x (K/4)]
    - [B]: packed 4x i8 per i32, col-major [N x (K/4)]
    - [C], [D]: i32, row-major [M x N]
    - Grid = [(M/16) * (N/8)], Block = [32]. *)
Definition print_int8_mma_kernel (arch entry : string) (sa sb : int8_sign)
    (M N K acc0_bound : Z) : option string :=
  if negb (int8_mma_params_okb arch entry sa sb M N K acc0_bound) then None
  else
    let k_words := Z.div K 4 in
    let k_tiles := Z.div K 32 in
    let n_tiles := Z.div N 8 in
    let a_len := normalized_decimal (M * k_words) in
    let b_len := normalized_decimal (N * k_words) in
    let cd_len := normalized_decimal (M * N) in
    let kw_s := normalized_decimal k_words in
    let kt_s := normalized_decimal k_tiles in
    let nt_s := normalized_decimal n_tiles in
    let n_s := normalized_decimal N in
    let ty_a := "memref<" ++ a_len ++ "xi32>" in
    let ty_b := "memref<" ++ b_len ++ "xi32>" in
    let ty_cd := "memref<" ++ cd_len ++ "xi32>" in
    let mnem := "mma.sync.aligned.m16n8k32.row.col.s32." ++
                int8_sign_str sa ++ "." ++ int8_sign_str sb ++ ".s32" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%A: " ++ ty_a ++ ", %B: " ++ ty_b ++ ", %C: " ++ ty_cd ++ ", %D: " ++ ty_cd ++
      ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %lane = gpu.thread_id x" ++ normalized_newline ++
      "      %c4 = arith.constant 4 : index" ++ normalized_newline ++
      "      %c8 = arith.constant 8 : index" ++ normalized_newline ++
      "      %c16 = arith.constant 16 : index" ++ normalized_newline ++
      "      %c2 = arith.constant 2 : index" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
      "      %cNT = arith.constant " ++ nt_s ++ " : index" ++ normalized_newline ++
      "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
      "      %cKW = arith.constant " ++ kw_s ++ " : index" ++ normalized_newline ++
      "      %cKT = arith.constant " ++ kt_s ++ " : index" ++ normalized_newline ++
      "      %tm = arith.divui %bid, %cNT : index" ++ normalized_newline ++
      "      %tn = arith.remui %bid, %cNT : index" ++ normalized_newline ++
      "      %gid = arith.divui %lane, %c4 : index" ++ normalized_newline ++
      "      %tid = arith.remui %lane, %c4 : index" ++ normalized_newline ++
      "      %row_base = arith.muli %tm, %c16 : index" ++ normalized_newline ++
      "      %col_base = arith.muli %tn, %c8 : index" ++ normalized_newline ++
      "      %r0 = arith.addi %row_base, %gid : index" ++ normalized_newline ++
      "      %r1 = arith.addi %r0, %c8 : index" ++ normalized_newline ++
      "      %tid2 = arith.muli %tid, %c2 : index" ++ normalized_newline ++
      "      %col0 = arith.addi %col_base, %tid2 : index" ++ normalized_newline ++
      "      %col1 = arith.addi %col0, %c1 : index" ++ normalized_newline ++
      "      %r0N = arith.muli %r0, %cN : index" ++ normalized_newline ++
      "      %r1N = arith.muli %r1, %cN : index" ++ normalized_newline ++
      "      %c0_idx = arith.addi %r0N, %col0 : index" ++ normalized_newline ++
      "      %c1_idx = arith.addi %r0N, %col1 : index" ++ normalized_newline ++
      "      %c2_idx = arith.addi %r1N, %col0 : index" ++ normalized_newline ++
      "      %c3_idx = arith.addi %r1N, %col1 : index" ++ normalized_newline ++
      "      %init0 = memref.load %C[%c0_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init1 = memref.load %C[%c1_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init2 = memref.load %C[%c2_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init3 = memref.load %C[%c3_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %a_row0 = arith.muli %r0, %cKW : index" ++ normalized_newline ++
      "      %a_row1 = arith.muli %r1, %cKW : index" ++ normalized_newline ++
      "      %b_col = arith.addi %col_base, %gid : index" ++ normalized_newline ++
      "      %b_row = arith.muli %b_col, %cKW : index" ++ normalized_newline ++
      "      %res:4 = scf.for %kt = %c0 to %cKT step %c1 iter_args(%acc0 = %init0, %acc1 = %init1, %acc2 = %init2, %acc3 = %init3) -> (i32, i32, i32, i32) {" ++ normalized_newline ++
      "        %k0w = arith.muli %kt, %c8 : index" ++ normalized_newline ++
      "        %k0t = arith.addi %k0w, %tid : index" ++ normalized_newline ++
      "        %k4t = arith.addi %k0t, %c4 : index" ++ normalized_newline ++
      "        %ia0 = arith.addi %a_row0, %k0t : index" ++ normalized_newline ++
      "        %ia1 = arith.addi %a_row1, %k0t : index" ++ normalized_newline ++
      "        %ia2 = arith.addi %a_row0, %k4t : index" ++ normalized_newline ++
      "        %ia3 = arith.addi %a_row1, %k4t : index" ++ normalized_newline ++
      "        %ib0 = arith.addi %b_row, %k0t : index" ++ normalized_newline ++
      "        %ib1 = arith.addi %b_row, %k4t : index" ++ normalized_newline ++
      "        %a0 = memref.load %A[%ia0] : " ++ ty_a ++ normalized_newline ++
      "        %a1 = memref.load %A[%ia1] : " ++ ty_a ++ normalized_newline ++
      "        %a2 = memref.load %A[%ia2] : " ++ ty_a ++ normalized_newline ++
      "        %a3 = memref.load %A[%ia3] : " ++ ty_a ++ normalized_newline ++
      "        %b0 = memref.load %B[%ib0] : " ++ ty_b ++ normalized_newline ++
      "        %b1 = memref.load %B[%ib1] : " ++ ty_b ++ normalized_newline ++
      "        %out = llvm.inline_asm has_side_effects """ ++ mnem ++
        " {$0, $1, $2, $3}, {$4, $5, $6, $7}, {$8, $9}, {$10, $11, $12, $13};"", " ++
        """=r,=r,=r,=r,r,r,r,r,r,r,r,r,r,r"" %a0, %a1, %a2, %a3, %b0, %b1, %acc0, %acc1, %acc2, %acc3 : " ++
        "(i32, i32, i32, i32, i32, i32, i32, i32, i32, i32) -> !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n0 = llvm.extractvalue %out[0] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n1 = llvm.extractvalue %out[1] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n2 = llvm.extractvalue %out[2] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n3 = llvm.extractvalue %out[3] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        scf.yield %n0, %n1, %n2, %n3 : i32, i32, i32, i32" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      memref.store %res#0, %D[%c0_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#1, %D[%c1_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#2, %D[%c2_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#3, %D[%c3_idx] : " ++ ty_cd ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 2. INT8 Hopper WGMMA ([wgmma.mma_async.sync.aligned.m64n16k32.s32.{s8,u8}.{s8,u8}], [sm_90a] only) *)

Definition int8_wgmma_params_okb (caps : target_capabilities) (arch entry : string)
    (sa sb : int8_sign) (M N K acc0_bound : Z) : bool :=
  String.eqb arch "sm_90a" &&
  capability_selectedb capability_wgmma caps "sm_90a" &&
  normalized_symbol entry &&
  int8_wgmma_tile_guard_ok sa sb 16 M N K acc0_bound &&
  Z.ltb 0 K &&
  Z.leb M 65536 && Z.leb N 65536 && Z.leb K 65536.

(** Complete tiled Hopper INT8 WGMMA kernel ([64x16x32], 128 threads/CTA):
    - Grid = [(M/64) * (N/16)], Block = [128] (1 warpgroup).
    - Loops over [kt = 0 .. K/32 - 1], staging 64x32 [A] and 32x16 [B] from
      global memory into 1024B-aligned 128B-swizzled shared memory
      ([smem_swizzle128(row, byte) = row * 128 + (byte ^ ((row & 7) * 16))]).
    - Encodes real PTX WGMMA descriptors:
      [((base & 0x3FFFF) >> 4) | (1 << 16) | (64 << 32) | (1 << 62)]
      (LBO = 16B, SBO = 1024B, swizzle = 128B = 1; constant = [4611686293305360384]).
    - Initializes all 8 [s32] accumulator registers from [C] and stores all 8
      to [D] via [MmaInt8Numerics.wgmma_int8_d_lane]. *)
Definition print_int8_wgmma_kernel (caps : target_capabilities) (arch entry : string)
    (sa sb : int8_sign) (M N K acc0_bound : Z) : option string :=
  if negb (int8_wgmma_params_okb caps arch entry sa sb M N K acc0_bound) then None
  else
    let k_words := Z.div K 4 in
    let k_tiles := Z.div K 32 in
    let n_tiles := Z.div N 16 in
    let a_len := normalized_decimal (M * k_words) in
    let b_len := normalized_decimal (N * k_words) in
    let cd_len := normalized_decimal (M * N) in
    let kw_s := normalized_decimal k_words in
    let kt_s := normalized_decimal k_tiles in
    let nt_s := normalized_decimal n_tiles in
    let n_s := normalized_decimal N in
    let ty_a := "memref<" ++ a_len ++ "xi32>" in
    let ty_b := "memref<" ++ b_len ++ "xi32>" in
    let ty_cd := "memref<" ++ cd_len ++ "xi32>" in
    let mnem := "wgmma.mma_async.sync.aligned.m64n16k32.s32." ++
                int8_sign_str sa ++ "." ++ int8_sign_str sb in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    llvm.mlir.global internal @kwg_smem() {addr_space = 3 : i32, alignment = 1024 : i64} : !llvm.array<10240 x i8>" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%A: " ++ ty_a ++ ", %B: " ++ ty_b ++ ", %C: " ++ ty_cd ++ ", %D: " ++ ty_cd ++
      ") kernel attributes {known_block_size = array<i32: 128, 1, 1>} {" ++ normalized_newline ++
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %c2 = arith.constant 2 : index" ++ normalized_newline ++
      "      %c4 = arith.constant 4 : index" ++ normalized_newline ++
      "      %c8 = arith.constant 8 : index" ++ normalized_newline ++
      "      %c9 = arith.constant 9 : index" ++ normalized_newline ++
      "      %c16 = arith.constant 16 : index" ++ normalized_newline ++
      "      %c32 = arith.constant 32 : index" ++ normalized_newline ++
      "      %c64 = arith.constant 64 : index" ++ normalized_newline ++
      "      %c128 = arith.constant 128 : index" ++ normalized_newline ++
      "      %c512 = arith.constant 512 : index" ++ normalized_newline ++
      "      %cNT = arith.constant " ++ nt_s ++ " : index" ++ normalized_newline ++
      "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
      "      %cKW = arith.constant " ++ kw_s ++ " : index" ++ normalized_newline ++
      "      %cKT = arith.constant " ++ kt_s ++ " : index" ++ normalized_newline ++
      "      %tm = arith.divui %bid, %cNT : index" ++ normalized_newline ++
      "      %tn = arith.remui %bid, %cNT : index" ++ normalized_newline ++
      "      %warp = arith.divui %tid, %c32 : index" ++ normalized_newline ++
      "      %lane = arith.remui %tid, %c32 : index" ++ normalized_newline ++
      "      %gid = arith.divui %lane, %c4 : index" ++ normalized_newline ++
      "      %tid_g = arith.remui %lane, %c4 : index" ++ normalized_newline ++
      "      %tm64 = arith.muli %tm, %c64 : index" ++ normalized_newline ++
      "      %tn16 = arith.muli %tn, %c16 : index" ++ normalized_newline ++
      "      %w16 = arith.muli %warp, %c16 : index" ++ normalized_newline ++
      "      %row_w = arith.addi %tm64, %w16 : index" ++ normalized_newline ++
      "      %row0 = arith.addi %row_w, %gid : index" ++ normalized_newline ++
      "      %row1 = arith.addi %row0, %c8 : index" ++ normalized_newline ++
      "      %tg2 = arith.muli %tid_g, %c2 : index" ++ normalized_newline ++
      "      %col0 = arith.addi %tn16, %tg2 : index" ++ normalized_newline ++
      "      %col1 = arith.addi %col0, %c1 : index" ++ normalized_newline ++
      "      %col2 = arith.addi %col0, %c8 : index" ++ normalized_newline ++
      "      %col3 = arith.addi %col0, %c9 : index" ++ normalized_newline ++
      "      %r0N = arith.muli %row0, %cN : index" ++ normalized_newline ++
      "      %r1N = arith.muli %row1, %cN : index" ++ normalized_newline ++
      "      %ic0 = arith.addi %r0N, %col0 : index" ++ normalized_newline ++
      "      %ic1 = arith.addi %r0N, %col1 : index" ++ normalized_newline ++
      "      %ic2 = arith.addi %r1N, %col0 : index" ++ normalized_newline ++
      "      %ic3 = arith.addi %r1N, %col1 : index" ++ normalized_newline ++
      "      %ic4 = arith.addi %r0N, %col2 : index" ++ normalized_newline ++
      "      %ic5 = arith.addi %r0N, %col3 : index" ++ normalized_newline ++
      "      %ic6 = arith.addi %r1N, %col2 : index" ++ normalized_newline ++
      "      %ic7 = arith.addi %r1N, %col3 : index" ++ normalized_newline ++
      "      %init0 = memref.load %C[%ic0] : " ++ ty_cd ++ normalized_newline ++
      "      %init1 = memref.load %C[%ic1] : " ++ ty_cd ++ normalized_newline ++
      "      %init2 = memref.load %C[%ic2] : " ++ ty_cd ++ normalized_newline ++
      "      %init3 = memref.load %C[%ic3] : " ++ ty_cd ++ normalized_newline ++
      "      %init4 = memref.load %C[%ic4] : " ++ ty_cd ++ normalized_newline ++
      "      %init5 = memref.load %C[%ic5] : " ++ ty_cd ++ normalized_newline ++
      "      %init6 = memref.load %C[%ic6] : " ++ ty_cd ++ normalized_newline ++
      "      %init7 = memref.load %C[%ic7] : " ++ ty_cd ++ normalized_newline ++
      "      %sp = llvm.mlir.addressof @kwg_smem : !llvm.ptr<3>" ++ normalized_newline ++
      "      %sa32 = llvm.ptrtoint %sp : !llvm.ptr<3> to i32" ++ normalized_newline ++
      "      %c8192_32 = arith.constant 8192 : i32" ++ normalized_newline ++
      "      %sb32 = arith.addi %sa32, %c8192_32 : i32" ++ normalized_newline ++
      "      %sa64 = arith.extui %sa32 : i32 to i64" ++ normalized_newline ++
      "      %sb64 = arith.extui %sb32 : i32 to i64" ++ normalized_newline ++
      "      %c4_64 = arith.constant 4 : i64" ++ normalized_newline ++
      "      %c16383 = arith.constant 16383 : i64" ++ normalized_newline ++
      "      %da_sh = arith.shrui %sa64, %c4_64 : i64" ++ normalized_newline ++
      "      %da_lo = arith.andi %da_sh, %c16383 : i64" ++ normalized_newline ++
      "      %db_sh = arith.shrui %sb64, %c4_64 : i64" ++ normalized_newline ++
      "      %db_lo = arith.andi %db_sh, %c16383 : i64" ++ normalized_newline ++
      "      %desc_hdr = arith.constant 4611686293305360384 : i64" ++ normalized_newline ++
      "      %da = arith.ori %da_lo, %desc_hdr : i64" ++ normalized_newline ++
      "      %db = arith.ori %db_lo, %desc_hdr : i64" ++ normalized_newline ++
      "      %c7_64 = arith.constant 7 : i64" ++ normalized_newline ++
      "      %c16_64 = arith.constant 16 : i64" ++ normalized_newline ++
      "      %c128_64 = arith.constant 128 : i64" ++ normalized_newline ++
      "      %c8192_64 = arith.constant 8192 : i64" ++ normalized_newline ++
      "      %b_lcol = arith.divui %tid, %c8 : index" ++ normalized_newline ++
      "      %b_lw = arith.remui %tid, %c8 : index" ++ normalized_newline ++
      "      %b_gcol = arith.addi %tn16, %b_lcol : index" ++ normalized_newline ++
      "      %b_row_base = arith.muli %b_gcol, %cKW : index" ++ normalized_newline ++
      "      %b_lcol64 = arith.index_cast %b_lcol : index to i64" ++ normalized_newline ++
      "      %b_lw64 = arith.index_cast %b_lw : index to i64" ++ normalized_newline ++
      "      %b_byte = arith.muli %b_lw64, %c4_64 : i64" ++ normalized_newline ++
      "      %b_sw_r = arith.andi %b_lcol64, %c7_64 : i64" ++ normalized_newline ++
      "      %b_sw_m = arith.muli %b_sw_r, %c16_64 : i64" ++ normalized_newline ++
      "      %b_sw_b = arith.xori %b_byte, %b_sw_m : i64" ++ normalized_newline ++
      "      %b_r128 = arith.muli %b_lcol64, %c128_64 : i64" ++ normalized_newline ++
      "      %b_srel = arith.addi %b_r128, %b_sw_b : i64" ++ normalized_newline ++
      "      %b_soff = arith.addi %c8192_64, %b_srel : i64" ++ normalized_newline ++
      "      %b_sptr = llvm.getelementptr %sp[%b_soff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
      "      %res:8 = scf.for %kt = %c0 to %cKT step %c1 iter_args(%acc0 = %init0, %acc1 = %init1, %acc2 = %init2, %acc3 = %init3, %acc4 = %init4, %acc5 = %init5, %acc6 = %init6, %acc7 = %init7) -> (i32, i32, i32, i32, i32, i32, i32, i32) {" ++ normalized_newline ++
      "        %k0w = arith.muli %kt, %c8 : index" ++ normalized_newline ++
      "        scf.for %wbase = %c0 to %c512 step %c128 {" ++ normalized_newline ++
      "          %widx = arith.addi %wbase, %tid : index" ++ normalized_newline ++
      "          %a_lrow = arith.divui %widx, %c8 : index" ++ normalized_newline ++
      "          %a_lw = arith.remui %widx, %c8 : index" ++ normalized_newline ++
      "          %a_grow = arith.addi %tm64, %a_lrow : index" ++ normalized_newline ++
      "          %a_rb = arith.muli %a_grow, %cKW : index" ++ normalized_newline ++
      "          %a_k = arith.addi %k0w, %a_lw : index" ++ normalized_newline ++
      "          %a_gidx = arith.addi %a_rb, %a_k : index" ++ normalized_newline ++
      "          %a_val = memref.load %A[%a_gidx] : " ++ ty_a ++ normalized_newline ++
      "          %a_lr64 = arith.index_cast %a_lrow : index to i64" ++ normalized_newline ++
      "          %a_lw64 = arith.index_cast %a_lw : index to i64" ++ normalized_newline ++
      "          %a_byte = arith.muli %a_lw64, %c4_64 : i64" ++ normalized_newline ++
      "          %a_sw_r = arith.andi %a_lr64, %c7_64 : i64" ++ normalized_newline ++
      "          %a_sw_m = arith.muli %a_sw_r, %c16_64 : i64" ++ normalized_newline ++
      "          %a_sw_b = arith.xori %a_byte, %a_sw_m : i64" ++ normalized_newline ++
      "          %a_r128 = arith.muli %a_lr64, %c128_64 : i64" ++ normalized_newline ++
      "          %a_soff = arith.addi %a_r128, %a_sw_b : i64" ++ normalized_newline ++
      "          %a_sptr = llvm.getelementptr %sp[%a_soff] : (!llvm.ptr<3>, i64) -> !llvm.ptr<3>, i8" ++ normalized_newline ++
      "          llvm.store %a_val, %a_sptr {alignment = 4 : i64} : i32, !llvm.ptr<3>" ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "        %b_k = arith.addi %k0w, %b_lw : index" ++ normalized_newline ++
      "        %b_gidx = arith.addi %b_row_base, %b_k : index" ++ normalized_newline ++
      "        %b_val = memref.load %B[%b_gidx] : " ++ ty_b ++ normalized_newline ++
      "        llvm.store %b_val, %b_sptr {alignment = 4 : i64} : i32, !llvm.ptr<3>" ++ normalized_newline ++
      "        llvm.inline_asm has_side_effects ""fence.proxy.async.shared::cta;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        gpu.barrier" ++ normalized_newline ++
      "        llvm.inline_asm has_side_effects ""wgmma.fence.sync.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        %out = llvm.inline_asm has_side_effects ""{ .reg .pred %pwg; setp.ne.u32 %pwg, 1, 0; " ++ mnem ++
        " {$0, $1, $2, $3, $4, $5, $6, $7}, $8, $9, %pwg; }"", " ++
        """=r,=r,=r,=r,=r,=r,=r,=r,l,l,0,1,2,3,4,5,6,7,~{memory}"" " ++
        "%da, %db, %acc0, %acc1, %acc2, %acc3, %acc4, %acc5, %acc6, %acc7 : " ++
        "(i64, i64, i32, i32, i32, i32, i32, i32, i32, i32) -> !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        llvm.inline_asm has_side_effects ""wgmma.commit_group.sync.aligned;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        llvm.inline_asm has_side_effects ""wgmma.wait_group.sync.aligned 0;"", ""~{memory}"" : () -> ()" ++ normalized_newline ++
      "        gpu.barrier" ++ normalized_newline ++
      "        %n0 = llvm.extractvalue %out[0] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n1 = llvm.extractvalue %out[1] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n2 = llvm.extractvalue %out[2] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n3 = llvm.extractvalue %out[3] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n4 = llvm.extractvalue %out[4] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n5 = llvm.extractvalue %out[5] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n6 = llvm.extractvalue %out[6] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n7 = llvm.extractvalue %out[7] : !llvm.struct<(i32, i32, i32, i32, i32, i32, i32, i32)>" ++ normalized_newline ++
      "        scf.yield %n0, %n1, %n2, %n3, %n4, %n5, %n6, %n7 : i32, i32, i32, i32, i32, i32, i32, i32" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      memref.store %res#0, %D[%ic0] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#1, %D[%ic1] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#2, %D[%ic2] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#3, %D[%ic3] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#4, %D[%ic4] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#5, %D[%ic5] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#6, %D[%ic6] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#7, %D[%ic7] : " ++ ty_cd ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 3. INT4 Ampere MMA ([mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32]) *)

Definition int4_mma_params_okb (arch entry : string) (sa sb : int4_sign)
    (k_tiles : nat) (acc0_bound : Z) : bool :=
  tc_arch_supportedb arch &&
  normalized_symbol entry &&
  Nat.ltb 0 k_tiles &&
  Z.leb 0 acc0_bound &&
  Z.leb (acc0_bound + 64 * Z.of_nat k_tiles * int4_max_prod sa sb) s32_max.

(** Emits a 16x8x(64*k_tiles) INT4 MMA kernel:
    - [A]: packed 8x i4 per i32, row-major [16 x (8 * k_tiles)]
    - [B]: packed 8x i4 per i32, col-major [8 x (8 * k_tiles)]
    - [C], [D]: i32, row-major [16 x 8]
    - Grid = [1], Block = [32]. *)
Definition print_int4_mma_kernel (arch entry : string) (sa sb : int4_sign)
    (k_tiles : nat) (acc0_bound : Z) : option string :=
  if negb (int4_mma_params_okb arch entry sa sb k_tiles acc0_bound) then None
  else
    let k_words := (8 * k_tiles)%nat in
    let a_len := normalized_natural (16 * k_words)%nat in
    let b_len := normalized_natural (8 * k_words)%nat in
    let kw_s := normalized_natural k_words in
    let kt_s := normalized_natural k_tiles in
    let ty_a := "memref<" ++ a_len ++ "xi32>" in
    let ty_b := "memref<" ++ b_len ++ "xi32>" in
    let ty_cd := "memref<128xi32>" in
    let mnem := "mma.sync.aligned.m16n8k64.row.col.s32." ++
                int4_sign_str sa ++ "." ++ int4_sign_str sb ++ ".s32" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%A: " ++ ty_a ++ ", %B: " ++ ty_b ++ ", %C: " ++ ty_cd ++ ", %D: " ++ ty_cd ++
      ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
      "      %lane = gpu.thread_id x" ++ normalized_newline ++
      "      %c4 = arith.constant 4 : index" ++ normalized_newline ++
      "      %c8 = arith.constant 8 : index" ++ normalized_newline ++
      "      %c2 = arith.constant 2 : index" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
      "      %cKW = arith.constant " ++ kw_s ++ " : index" ++ normalized_newline ++
      "      %cKT = arith.constant " ++ kt_s ++ " : index" ++ normalized_newline ++
      "      %gid = arith.divui %lane, %c4 : index" ++ normalized_newline ++
      "      %tid = arith.remui %lane, %c4 : index" ++ normalized_newline ++
      "      %r1 = arith.addi %gid, %c8 : index" ++ normalized_newline ++
      "      %col0 = arith.muli %tid, %c2 : index" ++ normalized_newline ++
      "      %col1 = arith.addi %col0, %c1 : index" ++ normalized_newline ++
      "      %r08 = arith.muli %gid, %c8 : index" ++ normalized_newline ++
      "      %r18 = arith.muli %r1, %c8 : index" ++ normalized_newline ++
      "      %c0_idx = arith.addi %r08, %col0 : index" ++ normalized_newline ++
      "      %c1_idx = arith.addi %r08, %col1 : index" ++ normalized_newline ++
      "      %c2_idx = arith.addi %r18, %col0 : index" ++ normalized_newline ++
      "      %c3_idx = arith.addi %r18, %col1 : index" ++ normalized_newline ++
      "      %init0 = memref.load %C[%c0_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init1 = memref.load %C[%c1_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init2 = memref.load %C[%c2_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %init3 = memref.load %C[%c3_idx] : " ++ ty_cd ++ normalized_newline ++
      "      %a_row0 = arith.muli %gid, %cKW : index" ++ normalized_newline ++
      "      %a_row1 = arith.muli %r1, %cKW : index" ++ normalized_newline ++
      "      %b_row = arith.muli %gid, %cKW : index" ++ normalized_newline ++
      "      %res:4 = scf.for %kt = %c0 to %cKT step %c1 iter_args(%acc0 = %init0, %acc1 = %init1, %acc2 = %init2, %acc3 = %init3) -> (i32, i32, i32, i32) {" ++ normalized_newline ++
      "        %k0w = arith.muli %kt, %c8 : index" ++ normalized_newline ++
      "        %k0t = arith.addi %k0w, %tid : index" ++ normalized_newline ++
      "        %k4t = arith.addi %k0t, %c4 : index" ++ normalized_newline ++
      "        %ia0 = arith.addi %a_row0, %k0t : index" ++ normalized_newline ++
      "        %ia1 = arith.addi %a_row1, %k0t : index" ++ normalized_newline ++
      "        %ia2 = arith.addi %a_row0, %k4t : index" ++ normalized_newline ++
      "        %ia3 = arith.addi %a_row1, %k4t : index" ++ normalized_newline ++
      "        %ib0 = arith.addi %b_row, %k0t : index" ++ normalized_newline ++
      "        %ib1 = arith.addi %b_row, %k4t : index" ++ normalized_newline ++
      "        %a0 = memref.load %A[%ia0] : " ++ ty_a ++ normalized_newline ++
      "        %a1 = memref.load %A[%ia1] : " ++ ty_a ++ normalized_newline ++
      "        %a2 = memref.load %A[%ia2] : " ++ ty_a ++ normalized_newline ++
      "        %a3 = memref.load %A[%ia3] : " ++ ty_a ++ normalized_newline ++
      "        %b0 = memref.load %B[%ib0] : " ++ ty_b ++ normalized_newline ++
      "        %b1 = memref.load %B[%ib1] : " ++ ty_b ++ normalized_newline ++
      "        %out = llvm.inline_asm has_side_effects """ ++ mnem ++
        " {$0, $1, $2, $3}, {$4, $5, $6, $7}, {$8, $9}, {$10, $11, $12, $13};"", " ++
        """=r,=r,=r,=r,r,r,r,r,r,r,r,r,r,r"" %a0, %a1, %a2, %a3, %b0, %b1, %acc0, %acc1, %acc2, %acc3 : " ++
        "(i32, i32, i32, i32, i32, i32, i32, i32, i32, i32) -> !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n0 = llvm.extractvalue %out[0] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n1 = llvm.extractvalue %out[1] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n2 = llvm.extractvalue %out[2] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        %n3 = llvm.extractvalue %out[3] : !llvm.struct<(i32, i32, i32, i32)>" ++ normalized_newline ++
      "        scf.yield %n0, %n1, %n2, %n3 : i32, i32, i32, i32" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      memref.store %res#0, %D[%c0_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#1, %D[%c1_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#2, %D[%c2_idx] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#3, %D[%c3_idx] : " ++ ty_cd ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 4. 2:4 Structured Sparse MMA ([mma.sp] on [sm_80], [mma.sp::ordered_metadata] on [sm_90a]) *)

Definition sparse_mma_params_okb (arch entry : string) (ordered_meta : bool) : bool :=
  tc_arch_supportedb arch &&
  normalized_symbol entry &&
  (if ordered_meta then String.eqb arch "sm_90a" else true).

(** Emits a 16x8x32 2:4 structured-sparse FP16->FP32 MMA kernel:
    - [compA]: compressed 16x16 f16 packed 2/word ([memref<128xi32>])
    - [meta]: per-lane 32-bit metadata word [e] ([memref<32xi32>], selector 0x0)
    - [B]: dense col-major 8x32 f16 packed 2/word ([memref<128xi32>])
    - [C], [D]: row-major 16x8 f32 ([memref<128xf32>]). *)
Definition print_sparse_mma_kernel (arch entry : string) (ordered_meta : bool)
    : option string :=
  if negb (sparse_mma_params_okb arch entry ordered_meta) then None
  else
    let mnem :=
      if ordered_meta then
        "mma.sp::ordered_metadata.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32"
      else
        "mma.sp.sync.aligned.m16n8k32.row.col.f32.f16.f16.f32" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%compA: memref<128xi32>, %meta: memref<32xi32>, %B: memref<128xi32>, %C: memref<128xf32>, %D: memref<128xf32>" ++
      ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
      "      %lane = gpu.thread_id x" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %c2 = arith.constant 2 : index" ++ normalized_newline ++
      "      %c4 = arith.constant 4 : index" ++ normalized_newline ++
      "      %c8 = arith.constant 8 : index" ++ normalized_newline ++
      "      %c12 = arith.constant 12 : index" ++ normalized_newline ++
      "      %c16 = arith.constant 16 : index" ++ normalized_newline ++
      "      %gid = arith.divui %lane, %c4 : index" ++ normalized_newline ++
      "      %tid = arith.remui %lane, %c4 : index" ++ normalized_newline ++
      "      %gid8 = arith.addi %gid, %c8 : index" ++ normalized_newline ++
      "      %ar0 = arith.muli %gid, %c8 : index" ++ normalized_newline ++
      "      %ar1 = arith.muli %gid8, %c8 : index" ++ normalized_newline ++
      "      %ia0 = arith.addi %ar0, %tid : index" ++ normalized_newline ++
      "      %ia1 = arith.addi %ar1, %tid : index" ++ normalized_newline ++
      "      %tid4 = arith.addi %tid, %c4 : index" ++ normalized_newline ++
      "      %ia2 = arith.addi %ar0, %tid4 : index" ++ normalized_newline ++
      "      %ia3 = arith.addi %ar1, %tid4 : index" ++ normalized_newline ++
      "      %a0 = memref.load %compA[%ia0] : memref<128xi32>" ++ normalized_newline ++
      "      %a1 = memref.load %compA[%ia1] : memref<128xi32>" ++ normalized_newline ++
      "      %a2 = memref.load %compA[%ia2] : memref<128xi32>" ++ normalized_newline ++
      "      %a3 = memref.load %compA[%ia3] : memref<128xi32>" ++ normalized_newline ++
      "      %br = arith.muli %gid, %c16 : index" ++ normalized_newline ++
      "      %ib0 = arith.addi %br, %tid : index" ++ normalized_newline ++
      "      %ib1 = arith.addi %br, %tid4 : index" ++ normalized_newline ++
      "      %tid8 = arith.addi %tid, %c8 : index" ++ normalized_newline ++
      "      %tid12 = arith.addi %tid, %c12 : index" ++ normalized_newline ++
      "      %ib2 = arith.addi %br, %tid8 : index" ++ normalized_newline ++
      "      %ib3 = arith.addi %br, %tid12 : index" ++ normalized_newline ++
      "      %b0 = memref.load %B[%ib0] : memref<128xi32>" ++ normalized_newline ++
      "      %b1 = memref.load %B[%ib1] : memref<128xi32>" ++ normalized_newline ++
      "      %b2 = memref.load %B[%ib2] : memref<128xi32>" ++ normalized_newline ++
      "      %b3 = memref.load %B[%ib3] : memref<128xi32>" ++ normalized_newline ++
      "      %e = memref.load %meta[%lane] : memref<32xi32>" ++ normalized_newline ++
      "      %col0 = arith.muli %tid, %c2 : index" ++ normalized_newline ++
      "      %col1 = arith.addi %col0, %c1 : index" ++ normalized_newline ++
      "      %ic0 = arith.addi %ar0, %col0 : index" ++ normalized_newline ++
      "      %ic1 = arith.addi %ar0, %col1 : index" ++ normalized_newline ++
      "      %ic2 = arith.addi %ar1, %col0 : index" ++ normalized_newline ++
      "      %ic3 = arith.addi %ar1, %col1 : index" ++ normalized_newline ++
      "      %c0 = memref.load %C[%ic0] : memref<128xf32>" ++ normalized_newline ++
      "      %c1v = memref.load %C[%ic1] : memref<128xf32>" ++ normalized_newline ++
      "      %c2v = memref.load %C[%ic2] : memref<128xf32>" ++ normalized_newline ++
      "      %c3v = memref.load %C[%ic3] : memref<128xf32>" ++ normalized_newline ++
      "      %out = llvm.inline_asm has_side_effects """ ++ mnem ++
        " {$0, $1, $2, $3}, {$4, $5, $6, $7}, {$8, $9, $10, $11}, {$12, $13, $14, $15}, $16, 0x0;"", " ++
        """=f,=f,=f,=f,r,r,r,r,r,r,r,r,f,f,f,f,r"" " ++
        "%a0, %a1, %a2, %a3, %b0, %b1, %b2, %b3, %c0, %c1v, %c2v, %c3v, %e : " ++
        "(i32, i32, i32, i32, i32, i32, i32, i32, f32, f32, f32, f32, i32) -> !llvm.struct<(f32, f32, f32, f32)>" ++ normalized_newline ++
      "      %d0 = llvm.extractvalue %out[0] : !llvm.struct<(f32, f32, f32, f32)>" ++ normalized_newline ++
      "      %d1 = llvm.extractvalue %out[1] : !llvm.struct<(f32, f32, f32, f32)>" ++ normalized_newline ++
      "      %d2 = llvm.extractvalue %out[2] : !llvm.struct<(f32, f32, f32, f32)>" ++ normalized_newline ++
      "      %d3 = llvm.extractvalue %out[3] : !llvm.struct<(f32, f32, f32, f32)>" ++ normalized_newline ++
      "      memref.store %d0, %D[%ic0] : memref<128xf32>" ++ normalized_newline ++
      "      memref.store %d1, %D[%ic1] : memref<128xf32>" ++ normalized_newline ++
      "      memref.store %d2, %D[%ic2] : memref<128xf32>" ++ normalized_newline ++
      "      memref.store %d3, %D[%ic3] : memref<128xf32>" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 5. FP64 DMMA ([mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64]) *)

Definition fp64_dmma_params_okb (arch entry : string) (k_tiles : nat) : bool :=
  tc_arch_supportedb arch &&
  normalized_symbol entry &&
  Nat.ltb 0 k_tiles.

(** Emits an 8x8x(4*k_tiles) FP64 DMMA kernel:
    - [A]: row-major [8 x (4 * k_tiles)] f64
    - [B]: col-major [8 x (4 * k_tiles)] f64 (col-major = [B_col[col * K + k]])
    - [C], [D]: row-major [8 x 8] f64. *)
Definition print_fp64_dmma_kernel (arch entry : string) (k_tiles : nat)
    : option string :=
  if negb (fp64_dmma_params_okb arch entry k_tiles) then None
  else
    let k_len := (4 * k_tiles)%nat in
    let ab_len := normalized_natural (8 * k_len)%nat in
    let k_s := normalized_natural k_len in
    let kt_s := normalized_natural k_tiles in
    let ty_ab := "memref<" ++ ab_len ++ "xf64>" in
    let ty_cd := "memref<64xf64>" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%A: " ++ ty_ab ++ ", %B: " ++ ty_ab ++ ", %C: " ++ ty_cd ++ ", %D: " ++ ty_cd ++
      ") kernel attributes {known_block_size = array<i32: 32, 1, 1>} {" ++ normalized_newline ++
      "      %lane = gpu.thread_id x" ++ normalized_newline ++
      "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
      "      %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "      %c2 = arith.constant 2 : index" ++ normalized_newline ++
      "      %c4 = arith.constant 4 : index" ++ normalized_newline ++
      "      %c8 = arith.constant 8 : index" ++ normalized_newline ++
      "      %cK = arith.constant " ++ k_s ++ " : index" ++ normalized_newline ++
      "      %cKT = arith.constant " ++ kt_s ++ " : index" ++ normalized_newline ++
      "      %gid = arith.divui %lane, %c4 : index" ++ normalized_newline ++
      "      %tid = arith.remui %lane, %c4 : index" ++ normalized_newline ++
      "      %r8 = arith.muli %gid, %c8 : index" ++ normalized_newline ++
      "      %col0 = arith.muli %tid, %c2 : index" ++ normalized_newline ++
      "      %col1 = arith.addi %col0, %c1 : index" ++ normalized_newline ++
      "      %ic0 = arith.addi %r8, %col0 : index" ++ normalized_newline ++
      "      %ic1 = arith.addi %r8, %col1 : index" ++ normalized_newline ++
      "      %init0 = memref.load %C[%ic0] : " ++ ty_cd ++ normalized_newline ++
      "      %init1 = memref.load %C[%ic1] : " ++ ty_cd ++ normalized_newline ++
      "      %row_k = arith.muli %gid, %cK : index" ++ normalized_newline ++
      "      %res:2 = scf.for %kt = %c0 to %cKT step %c1 iter_args(%acc0 = %init0, %acc1 = %init1) -> (f64, f64) {" ++ normalized_newline ++
      "        %k0 = arith.muli %kt, %c4 : index" ++ normalized_newline ++
      "        %kk = arith.addi %k0, %tid : index" ++ normalized_newline ++
      "        %iab = arith.addi %row_k, %kk : index" ++ normalized_newline ++
      "        %va = memref.load %A[%iab] : " ++ ty_ab ++ normalized_newline ++
      "        %vb = memref.load %B[%iab] : " ++ ty_ab ++ normalized_newline ++
      "        %out = llvm.inline_asm has_side_effects ""mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64 {$0, $1}, {$2}, {$3}, {$4, $5};"", ""=d,=d,d,d,d,d"" %va, %vb, %acc0, %acc1 : (f64, f64, f64, f64) -> !llvm.struct<(f64, f64)>" ++ normalized_newline ++
      "        %n0 = llvm.extractvalue %out[0] : !llvm.struct<(f64, f64)>" ++ normalized_newline ++
      "        %n1 = llvm.extractvalue %out[1] : !llvm.struct<(f64, f64)>" ++ normalized_newline ++
      "        scf.yield %n0, %n1 : f64, f64" ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      memref.store %res#0, %D[%ic0] : " ++ ty_cd ++ normalized_newline ++
      "      memref.store %res#1, %D[%ic1] : " ++ ty_cd ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).
