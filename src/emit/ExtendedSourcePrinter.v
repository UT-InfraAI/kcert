(** * Extended Source IR GPU MLIR Printer

    Emits verified, executable [gpu.module] MLIR lowering cleanly via
    [mlir-opt] -> [ptxas -arch=sm_80 -O3 --fmad=false] and [sm_90a]
    with zero warnings for all 4 [ExtendedSourceIR] families:
    1. [f64] elementwise & ordered dot product ([memref<Nxf64>]);
    2. Bounded [scf.while] with explicit positive variant bound & decrease;
    3. Phase-separated [memref.atomic_rmw] ([addf]/[addi]/[maxs]/[mins]);
    4. Varlen [cu_seqlens] ragged indirect gather + per-sequence reduction.

    Soundness certificates live in [Kcert.Core.ExtendedSourceEmission]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import AtomicReduction.
From Kcert.Analyses.admission Require Import ExtendedSourceAdmission.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

Inductive ext_source_kernel_cfg : Type :=
| ExtCfgF64 (cfg : ext_f64_kernel_cfg)
| ExtCfgBoundedWhile (cfg : ext_bounded_while_cfg)
| ExtCfgAtomicRmw (cfg : ext_atomic_rmw_cfg)
| ExtCfgVarlenIndirect (cfg : ext_varlen_indirect_cfg).

Definition ext_source_cfg_arch (cfg : ext_source_kernel_cfg) : string :=
  match cfg with
  | ExtCfgF64 c => efk_arch c
  | ExtCfgBoundedWhile c => ebw_arch c
  | ExtCfgAtomicRmw c => ear_arch c
  | ExtCfgVarlenIndirect c => evi_arch c
  end.

(** ** 1. IEEE 754 binary64 ([f64]) elementwise & dot kernels *)

Definition print_ext_f64_op_body (op : ext_f64_op) : string :=
  match op with
  | ExtF64Add =>
      "        %res = arith.addf %va, %vb : f64" ++ normalized_newline
  | ExtF64Sub =>
      "        %res = arith.subf %va, %vb : f64" ++ normalized_newline
  | ExtF64Mul =>
      "        %res = arith.mulf %va, %vb : f64" ++ normalized_newline
  | ExtF64Div =>
      "        %res = arith.divf %va, %vb : f64" ++ normalized_newline
  | ExtF64Sqrt =>
      "        %res = llvm.inline_asm ""sqrt.rn.f64 $0, $1;"", ""=d,d"" %va : (f64) -> f64" ++ normalized_newline
  | ExtF64Cmp | ExtF64Select =>
      "        %cmp = arith.cmpf ogt, %va, %vb : f64" ++ normalized_newline ++
      "        %res = arith.select %cmp, %va, %vb : f64" ++ normalized_newline
  end.

Definition print_ext_f64_kernel (entry : string) (cfg : ext_f64_kernel_cfg) : option string :=
  if negb (normalized_symbol entry && check_ext_f64_kernelb cfg) then None
  else
    let n_s := normalized_natural (efk_n cfg) in
    let b_s := normalized_natural (efk_block cfg) in
    let ty_n := "memref<" ++ n_s ++ "xf64>" in
    match efk_kind cfg with
    | ExtF64Elementwise =>
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%a: " ++ ty_n ++ ", %b: " ++ ty_n ++ ", %out: " ++ ty_n ++
          ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %bid = gpu.block_id x" ++ normalized_newline ++
          "      %bdim = gpu.block_dim x" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
          "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
          "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
          "      %inb = arith.cmpi ult, %gid, %cN : index" ++ normalized_newline ++
          "      scf.if %inb {" ++ normalized_newline ++
          "        %va = memref.load %a[%gid] : " ++ ty_n ++ normalized_newline ++
          "        %vb = memref.load %b[%gid] : " ++ ty_n ++ normalized_newline ++
          print_ext_f64_op_body (efk_op cfg) ++
          "        memref.store %res, %out[%gid] : " ++ ty_n ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    | ExtF64Dot =>
        Some (
          "module attributes {gpu.container_module} {" ++ normalized_newline ++
          "  gpu.module @device {" ++ normalized_newline ++
          "    gpu.func @" ++ entry ++
          "(%a: " ++ ty_n ++ ", %b: " ++ ty_n ++ ", %out: memref<1xf64>" ++
          ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
          "      %tid = gpu.thread_id x" ++ normalized_newline ++
          "      %c0 = arith.constant 0 : index" ++ normalized_newline ++
          "      %is0 = arith.cmpi eq, %tid, %c0 : index" ++ normalized_newline ++
          "      scf.if %is0 {" ++ normalized_newline ++
          "        %c1 = arith.constant 1 : index" ++ normalized_newline ++
          "        %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
          "        %zero = arith.constant 0.0 : f64" ++ normalized_newline ++
          "        %sum = scf.for %i = %c0 to %cN step %c1 iter_args(%acc = %zero) -> (f64) {" ++ normalized_newline ++
          "          %va = memref.load %a[%i] : " ++ ty_n ++ normalized_newline ++
          "          %vb = memref.load %b[%i] : " ++ ty_n ++ normalized_newline ++
          "          %prod = arith.mulf %va, %vb : f64" ++ normalized_newline ++
          "          %next = arith.addf %acc, %prod : f64" ++ normalized_newline ++
          "          scf.yield %next : f64" ++ normalized_newline ++
          "        }" ++ normalized_newline ++
          "        memref.store %sum, %out[%c0] : memref<1xf64>" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** ** 2. Bounded [scf.while] kernel *)

Definition print_ext_bounded_while_kernel (entry : string) (cfg : ext_bounded_while_cfg)
    : option string :=
  if negb (normalized_symbol entry && check_ext_bounded_whileb cfg) then None
  else
    let n_s := normalized_natural (ebw_n cfg) in
    let b_s := normalized_natural (ebw_block cfg) in
    let max_s := normalized_natural (Z.to_nat (ebw_max_iters cfg)) in
    let dec_s := normalized_natural (Z.to_nat (ebw_step_dec cfg)) in
    let ty_n := "memref<" ++ n_s ++ "xi32>" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%init: " ++ ty_n ++ ", %out: " ++ ty_n ++
      ") kernel attributes {known_block_size = array<i32: " ++ b_s ++ ", 1, 1>} {" ++ normalized_newline ++
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %bdim = gpu.block_dim x" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
      "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
      "      %cN = arith.constant " ++ n_s ++ " : index" ++ normalized_newline ++
      "      %inb = arith.cmpi ult, %gid, %cN : index" ++ normalized_newline ++
      "      scf.if %inb {" ++ normalized_newline ++
      "        %raw = memref.load %init[%gid] : " ++ ty_n ++ normalized_newline ++
      "        %c0_i32 = arith.constant 0 : i32" ++ normalized_newline ++
      "        %cMax_i32 = arith.constant " ++ max_s ++ " : i32" ++ normalized_newline ++
      "        %cDec_i32 = arith.constant " ++ dec_s ++ " : i32" ++ normalized_newline ++
      "        %ge0 = arith.cmpi sge, %raw, %c0_i32 : i32" ++ normalized_newline ++
      "        %cl0 = arith.select %ge0, %raw, %c0_i32 : i32" ++ normalized_newline ++
      "        %leM = arith.cmpi sle, %cl0, %cMax_i32 : i32" ++ normalized_newline ++
      "        %k0 = arith.select %leM, %cl0, %cMax_i32 : i32" ++ normalized_newline ++
      "        %res:2 = scf.while (%k = %k0, %acc = %c0_i32) : (i32, i32) -> (i32, i32) {" ++ normalized_newline ++
      "          %cond = arith.cmpi sgt, %k, %c0_i32 : i32" ++ normalized_newline ++
      "          scf.condition(%cond) %k, %acc : i32, i32" ++ normalized_newline ++
      "        } do {" ++ normalized_newline ++
      "        ^bb0(%kb: i32, %accb: i32):" ++ normalized_newline ++
      "          %next_acc = arith.addi %accb, %kb : i32" ++ normalized_newline ++
      "          %next_k = arith.subi %kb, %cDec_i32 : i32" ++ normalized_newline ++
      "          scf.yield %next_k, %next_acc : i32, i32" ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "        memref.store %res#1, %out[%gid] : " ++ ty_n ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

(** ** 3. Phase-separated [memref.atomic_rmw] kernel *)

Definition ext_atomic_rmw_mlir_info (op : atomic_op) : option (string * string) :=
  match op with
  | AtomAddF32 => Some ("addf", "f32")
  | AtomAddI32 => Some ("addi", "i32")
  | AtomMaxI32 => Some ("maxs", "i32")
  | AtomMinI32 => Some ("mins", "i32")
  | _ => None
  end.

Definition print_ext_atomic_rmw_kernel (entry : string) (cfg : ext_atomic_rmw_cfg)
    : option string :=
  if negb (normalized_symbol entry && check_ext_atomic_rmwb cfg) then None
  else
    match ext_atomic_rmw_mlir_info (ear_op cfg) with
    | None => None
    | Some (rmw_kind, mlir_ty) =>
        let ne_s := normalized_natural (ear_n_elems cfg) in
        let ol_s := normalized_natural (ear_out_len cfg) in
        let b_s := normalized_natural (ear_block cfg) in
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
          "          %idx_ix = arith.index_cast %raw_idx : i32 to index" ++ normalized_newline ++
          "          %val = memref.load %vals[%gid] : " ++ ty_val ++ normalized_newline ++
          "          %old = memref.atomic_rmw " ++ rmw_kind ++ " %val, %out[%idx_ix] : (" ++
                     mlir_ty ++ ", " ++ ty_out ++ ") -> " ++ mlir_ty ++ normalized_newline ++
          "        }" ++ normalized_newline ++
          "      }" ++ normalized_newline ++
          "      gpu.return" ++ normalized_newline ++
          "    }" ++ normalized_newline ++
          "  }" ++ normalized_newline ++
          "}" ++ normalized_newline)
    end.

(** ** 4. Varlen [cu_seqlens] ragged gather + per-sequence reduction kernel *)

Definition print_ext_varlen_gather_reduce_kernel (entry : string) (cfg : ext_varlen_indirect_cfg)
    : option string :=
  if negb (normalized_symbol entry && check_ext_varlen_indirectb cfg) then None
  else
    let cu_len := List.length (evi_cu_seqlens cfg) in
    let batches := pred cu_len in
    let tot := Z.to_nat (evi_total_tokens cfg) in
    let cu_s := normalized_natural cu_len in
    let b_cnt_s := normalized_natural batches in
    let tot_s := normalized_natural tot in
    let blk_s := normalized_natural (evi_block cfg) in
    let ty_cu := "memref<" ++ cu_s ++ "xi32>" in
    let ty_data := "memref<" ++ tot_s ++ "xf32>" in
    let ty_out := "memref<" ++ b_cnt_s ++ "xf32>" in
    Some (
      "module attributes {gpu.container_module} {" ++ normalized_newline ++
      "  gpu.module @device {" ++ normalized_newline ++
      "    gpu.func @" ++ entry ++
      "(%cu_seqlens: " ++ ty_cu ++ ", %data: " ++ ty_data ++ ", %out: " ++ ty_out ++
      ") kernel attributes {known_block_size = array<i32: " ++ blk_s ++ ", 1, 1>} {" ++ normalized_newline ++
      "      %bid = gpu.block_id x" ++ normalized_newline ++
      "      %bdim = gpu.block_dim x" ++ normalized_newline ++
      "      %tid = gpu.thread_id x" ++ normalized_newline ++
      "      %base = arith.muli %bid, %bdim : index" ++ normalized_newline ++
      "      %gid = arith.addi %base, %tid : index" ++ normalized_newline ++
      "      %cB = arith.constant " ++ b_cnt_s ++ " : index" ++ normalized_newline ++
      "      %inb = arith.cmpi ult, %gid, %cB : index" ++ normalized_newline ++
      "      scf.if %inb {" ++ normalized_newline ++
      "        %c1 = arith.constant 1 : index" ++ normalized_newline ++
      "        %next_b = arith.addi %gid, %c1 : index" ++ normalized_newline ++
      "        %s_i32 = memref.load %cu_seqlens[%gid] : " ++ ty_cu ++ normalized_newline ++
      "        %e_i32 = memref.load %cu_seqlens[%next_b] : " ++ ty_cu ++ normalized_newline ++
      "        %start = arith.index_cast %s_i32 : i32 to index" ++ normalized_newline ++
      "        %end = arith.index_cast %e_i32 : i32 to index" ++ normalized_newline ++
      "        %zero = arith.constant 0.0 : f32" ++ normalized_newline ++
      "        %sum = scf.for %tok = %start to %end step %c1 iter_args(%acc = %zero) -> (f32) {" ++ normalized_newline ++
      "          %val = memref.load %data[%tok] : " ++ ty_data ++ normalized_newline ++
      "          %next = arith.addf %acc, %val : f32" ++ normalized_newline ++
      "          scf.yield %next : f32" ++ normalized_newline ++
      "        }" ++ normalized_newline ++
      "        memref.store %sum, %out[%gid] : " ++ ty_out ++ normalized_newline ++
      "      }" ++ normalized_newline ++
      "      gpu.return" ++ normalized_newline ++
      "    }" ++ normalized_newline ++
      "  }" ++ normalized_newline ++
      "}" ++ normalized_newline).

Definition print_extended_source_kernel (entry : string) (cfg : ext_source_kernel_cfg)
    : option string :=
  match cfg with
  | ExtCfgF64 c => print_ext_f64_kernel entry c
  | ExtCfgBoundedWhile c => print_ext_bounded_while_kernel entry c
  | ExtCfgAtomicRmw c => print_ext_atomic_rmw_kernel entry c
  | ExtCfgVarlenIndirect c => print_ext_varlen_gather_reduce_kernel entry c
  end.
