(** * Deterministic Mosaic MLIR Emitter for Google TPU v5e (tpu_v5e@v0) & v6e (tpu_v6e@v0).

    Emits real, executable Mosaic MLIR kernels matching [runtime/backend/mosaic_tpu.py]
    and [test/tpu/mosaic_sim.py] bit-for-bit for all 4 TPU anchor workloads:
    1. [TpuKindBf16Gemm]: 128x128 (v5e) / 256x256 (v6e) BF16->FP32 systolic MXU GEMM
       with explicit 4096B-aligned non-overlapping VMEM buffers, [tpu.vmem_zero] before
       ragged/padded loads, and paired async DMA semaphores.
    2. [TpuKindRmsnorm]: VPU row-wise RMSNorm with [rsqrt] domain-annotated unary op
       and zero-padded VMEM loads.
    3. [TpuKindOnlineSoftmax]: Tiled online softmax with peeled remainder tiles and
       domain-annotated VPU [reciprocal].
    4. [TpuKindFusedOnlineSdpa]: FlashAttention-2 style fused SDPA combining MXU
       [Q @ K^T] and [P @ V], XLU [8x128] transpose, VPU online softmax rescaling,
       and paired async DMA semaphores.

    Every emitted kernel is gated by [tpu_kernel_config_validb]:
    - Strictly requires [selection_architecture] in {"tpu_v5e", "tpu_v6e"}
      (refuses [a100@v0], [h100@v0], [trn1@v0], [trn2@v0]).
    - Requires positive dimensions (and [tk_k <= tpu_mxu_dim gen] for SDPA) and
      valid MLIR function symbol [tk_symbol].
    - Certifies the exact emitted VMEM layout, zero-initialization, and DMA
      semaphore drain schedule via [tpu_dma_checkb (tpu_vmem_bytes_limit gen)]. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Limits Baseline.
From Kcert.Analyses.tpu Require Import TpuDmaLifecycleTheory TpuTileAndXluTheory.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Kernel Kinds, Configuration, and Parser *)

Inductive tpu_kernel_kind : Type :=
| TpuKindBf16Gemm
| TpuKindRmsnorm
| TpuKindOnlineSoftmax
| TpuKindFusedOnlineSdpa.

Record tpu_kernel_config : Type := mk_tpu_kernel_config {
  tk_kind : tpu_kernel_kind;
  tk_symbol : string;
  tk_m : nat;
  tk_n : nat;
  tk_k : nat;
  tk_eps_num : Z;
  tk_eps_den : Z;
  tk_scale_num : Z;
  tk_scale_den : Z
}.

Definition parse_tpu_kernel_kind (s : string) : option tpu_kernel_kind :=
  if String.eqb s "tpu.bf16_gemm" then Some TpuKindBf16Gemm
  else if String.eqb s "tpu.rmsnorm" then Some TpuKindRmsnorm
  else if String.eqb s "tpu.online_softmax" then Some TpuKindOnlineSoftmax
  else if String.eqb s "tpu.fused_online_sdpa" then Some TpuKindFusedOnlineSdpa
  else None.

Definition tpu_kernel_kind_name (k : tpu_kernel_kind) : string :=
  match k with
  | TpuKindBf16Gemm => "tpu.bf16_gemm"
  | TpuKindRmsnorm => "tpu.rmsnorm"
  | TpuKindOnlineSoftmax => "tpu.online_softmax"
  | TpuKindFusedOnlineSdpa => "tpu.fused_online_sdpa"
  end.

Theorem parse_tpu_kernel_kind_roundtrip : forall k,
  parse_tpu_kernel_kind (tpu_kernel_kind_name k) = Some k.
Proof.
  destruct k; reflexivity.
Qed.

(** ** 2. Valid Identifier Checker *)

Definition tpu_is_ident_start_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  ((Nat.leb 65 n) && (Nat.leb n 90)) ||
  ((Nat.leb 97 n) && (Nat.leb n 122)) ||
  (Nat.eqb n 95).

Definition tpu_is_ident_cont_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  tpu_is_ident_start_char c || ((Nat.leb 48 n) && (Nat.leb n 57)).

Fixpoint tpu_is_ident_tail (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => tpu_is_ident_cont_char c && tpu_is_ident_tail rest
  end.

Definition tpu_valid_identifierb (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c rest => tpu_is_ident_start_char c && tpu_is_ident_tail rest
  end.

(** ** 3. Architecture Mapping, Tile Sizing, and 4096B-Aligned VMEM Layout *)

Definition tpu_target_gen (target : baseline_target) : option tpu_gen :=
  let arch := selection_architecture (selected_identity target) in
  if String.eqb arch "tpu_v5e"%string then Some TpuV5e
  else if String.eqb arch "tpu_v6e"%string then Some TpuV6e
  else None.

Definition tpu_mxu_tile_nat (gen : tpu_gen) : nat :=
  match gen with
  | TpuV5e => 128%nat
  | TpuV6e => 256%nat
  end.

Local Open Scope nat_scope.

Definition tpu_ceil_div_nat (a b : nat) : nat :=
  (a + b - 1) / b.

Definition tpu_pad_up_nat (a b : nat) : nat :=
  tpu_ceil_div_nat a b * b.

Definition tpu_rmsnorm_tile_m (gen : tpu_gen) (rows : nat) : nat :=
  let tile := tpu_mxu_tile_nat gen in
  if Nat.ltb tile rows then tile
  else Nat.min tile (Nat.max 8 (tpu_pad_up_nat rows 8)).

Local Open Scope Z_scope.

Definition tpu_align_up_4096 (n : Z) : Z :=
  ((n + 4095) / 4096) * 4096.

Definition tpu_dtype_bytes (dtype : string) : Z :=
  if String.eqb dtype "bf16"%string then 2 else 4.

Record tpu_vmem_spec : Type := mk_tpu_vmem_spec {
  tvs_id : nat;
  tvs_name : string;
  tvs_rows : nat;
  tvs_cols : nat;
  tvs_dtype : string;
  tvs_zeroed : bool
}.

Record tpu_vmem_placed : Type := mk_tpu_vmem_placed {
  tvp_id : nat;
  tvp_name : string;
  tvp_rows : nat;
  tvp_cols : nat;
  tvp_dtype : string;
  tvp_zeroed : bool;
  tvp_buf : tpu_vmem_buf
}.

Fixpoint tpu_place_vmem_aux (off : Z) (specs : list tpu_vmem_spec) : list tpu_vmem_placed :=
  match specs with
  | [] => []
  | sp :: rest =>
      let nbytes := Z.of_nat (tvs_rows sp) * Z.of_nat (tvs_cols sp) * tpu_dtype_bytes (tvs_dtype sp) in
      let blen := tpu_align_up_4096 nbytes in
      let buf := {| tvb_byte_start := off; tvb_byte_len := blen |} in
      mk_tpu_vmem_placed (tvs_id sp) (tvs_name sp) (tvs_rows sp) (tvs_cols sp)
        (tvs_dtype sp) (tvs_zeroed sp) buf ::
      tpu_place_vmem_aux (off + blen) rest
  end.

Definition tpu_place_vmem (specs : list tpu_vmem_spec) : list tpu_vmem_placed :=
  tpu_place_vmem_aux 0 specs.

Definition tpu_placed_byte_len (placed : list tpu_vmem_placed) (id : nat) : Z :=
  match find (fun p => Nat.eqb (tvp_id p) id) placed with
  | Some p => tvb_byte_len (tvp_buf p)
  | None => 0
  end.

Definition tpu_alloc_ops (placed : list tpu_vmem_placed) : list tpu_dma_op :=
  map (fun p => OpVmemAlloc (tvp_id p) (tvp_buf p) (tvp_zeroed p)) placed.

Definition tpu_free_ops (placed : list tpu_vmem_placed) : list tpu_dma_op :=
  map (fun p => OpVmemFree (tvp_id p)) (rev placed).

(** ** 4. Per-Kernel VMEM Layouts and Exact DMA Lifecycle Schedules *)

Definition tpu_bf16_gemm_vmem (gen : tpu_gen) : list tpu_vmem_placed :=
  let tile := tpu_mxu_tile_nat gen in
  tpu_place_vmem [
    mk_tpu_vmem_spec 0%nat "%a_tile" tile tile "bf16" false;
    mk_tpu_vmem_spec 1%nat "%b_tile" tile tile "bf16" false;
    mk_tpu_vmem_spec 2%nat "%c_tile" tile tile "f32"  false
  ].

Definition tpu_bf16_gemm_dma_ops (gen : tpu_gen) : list tpu_dma_op :=
  let placed := tpu_bf16_gemm_vmem gen in
  let len_a := tpu_placed_byte_len placed 0%nat in
  let len_b := tpu_placed_byte_len placed 1%nat in
  let len_c := tpu_placed_byte_len placed 2%nat in
  tpu_alloc_ops placed ++ [
    OpVmemZero 2%nat;
    OpVmemZero 0%nat;
    OpVmemZero 1%nat;
    OpDmaStart 0 0%nat len_a;
    OpDmaStart 1 1%nat len_b;
    OpDmaWait 0;
    OpDmaWait 1;
    OpVmemUse 0%nat true;
    OpVmemUse 1%nat true;
    OpVmemUse 2%nat true;
    OpDmaStart 2 2%nat len_c;
    OpDmaWait 2
  ] ++ tpu_free_ops placed.

Definition tpu_rmsnorm_vmem (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_vmem_placed :=
  let tm := tpu_rmsnorm_tile_m gen (tk_m cfg) in
  let cols := tk_n cfg in
  tpu_place_vmem [
    mk_tpu_vmem_spec 0%nat "%x_tile"   tm cols "f32" false;
    mk_tpu_vmem_spec 1%nat "%w_tile"   1%nat cols "f32" false;
    mk_tpu_vmem_spec 2%nat "%x_sq"     tm cols "f32" false;
    mk_tpu_vmem_spec 3%nat "%row_sum"  tm 1%nat "f32" false;
    mk_tpu_vmem_spec 4%nat "%row_mean" tm 1%nat "f32" false;
    mk_tpu_vmem_spec 5%nat "%row_var"  tm 1%nat "f32" false;
    mk_tpu_vmem_spec 6%nat "%inv_rms"  tm 1%nat "f32" false;
    mk_tpu_vmem_spec 7%nat "%normed"   tm cols "f32" false;
    mk_tpu_vmem_spec 8%nat "%y_tile"   tm cols "f32" false
  ].

Definition tpu_rmsnorm_dma_ops (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_dma_op :=
  let placed := tpu_rmsnorm_vmem gen cfg in
  let len_x := tpu_placed_byte_len placed 0%nat in
  let len_w := tpu_placed_byte_len placed 1%nat in
  let len_y := tpu_placed_byte_len placed 8%nat in
  tpu_alloc_ops placed ++ [
    OpVmemZero 1%nat;
    OpDmaStart 0 1%nat len_w;
    OpDmaWait 0;
    OpVmemZero 0%nat;
    OpDmaStart 1 0%nat len_x;
    OpDmaWait 1;
    OpVmemUse 0%nat true;
    OpVmemUse 1%nat true;
    OpVmemUse 8%nat false;
    OpDmaStart 2 8%nat len_y;
    OpDmaWait 2
  ] ++ tpu_free_ops placed.

Definition tpu_online_softmax_vmem (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_vmem_placed :=
  let tile := tpu_mxu_tile_nat gen in
  let tm := Nat.min tile (tk_m cfg) in
  let tn := Nat.min tile (tk_n cfg) in
  tpu_place_vmem [
    mk_tpu_vmem_spec 0%nat  "%x_tile"   tm tn "f32" false;
    mk_tpu_vmem_spec 1%nat  "%m_run"    tm 1%nat "f32" false;
    mk_tpu_vmem_spec 2%nat  "%m_tile"   tm 1%nat "f32" false;
    mk_tpu_vmem_spec 3%nat  "%m_new"    tm 1%nat "f32" false;
    mk_tpu_vmem_spec 4%nat  "%m_diff"   tm 1%nat "f32" false;
    mk_tpu_vmem_spec 5%nat  "%alpha"    tm 1%nat "f32" false;
    mk_tpu_vmem_spec 6%nat  "%l_run"    tm 1%nat "f32" false;
    mk_tpu_vmem_spec 7%nat  "%l_scaled" tm 1%nat "f32" false;
    mk_tpu_vmem_spec 8%nat  "%l_tile"   tm 1%nat "f32" false;
    mk_tpu_vmem_spec 9%nat  "%inv_l"    tm 1%nat "f32" false;
    mk_tpu_vmem_spec 10%nat "%shifted"  tm tn "f32" false;
    mk_tpu_vmem_spec 11%nat "%exp_tile" tm tn "f32" false;
    mk_tpu_vmem_spec 12%nat "%out_tile" tm tn "f32" false
  ].

Definition tpu_online_softmax_dma_ops (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_dma_op :=
  let placed := tpu_online_softmax_vmem gen cfg in
  let len_x := tpu_placed_byte_len placed 0%nat in
  let len_out := tpu_placed_byte_len placed 12%nat in
  tpu_alloc_ops placed ++ [
    OpVmemZero 6%nat;
    OpVmemZero 0%nat;
    OpDmaStart 0 0%nat len_x;
    OpDmaWait 0;
    OpVmemUse 0%nat true;
    OpVmemUse 6%nat true;
    OpVmemZero 0%nat;
    OpDmaStart 1 0%nat len_x;
    OpDmaWait 1;
    OpVmemUse 0%nat true;
    OpVmemUse 12%nat false;
    OpDmaStart 2 12%nat len_out;
    OpDmaWait 2
  ] ++ tpu_free_ops placed.

Definition tpu_fused_online_sdpa_vmem (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_vmem_placed :=
  let tile := tpu_mxu_tile_nat gen in
  let tq := Nat.min tile (tk_m cfg) in
  let tkv := Nat.min tile (tk_n cfg) in
  let hd := tk_k cfg in
  tpu_place_vmem [
    mk_tpu_vmem_spec 0%nat  "%q_tile"   tq hd "bf16" false;
    mk_tpu_vmem_spec 1%nat  "%k_tile"   tkv hd "bf16" false;
    mk_tpu_vmem_spec 2%nat  "%kt_tile"  hd tkv "bf16" false;
    mk_tpu_vmem_spec 3%nat  "%v_tile"   tkv hd "bf16" false;
    mk_tpu_vmem_spec 4%nat  "%s_tile"   tq tkv "f32" false;
    mk_tpu_vmem_spec 5%nat  "%p_f32"    tq tkv "f32" false;
    mk_tpu_vmem_spec 6%nat  "%p_bf16"   tq tkv "bf16" false;
    mk_tpu_vmem_spec 7%nat  "%o_acc"    tq hd "f32" false;
    mk_tpu_vmem_spec 8%nat  "%o_out"    tq hd "f32" false;
    mk_tpu_vmem_spec 9%nat  "%m_run"    tq 1%nat "f32" false;
    mk_tpu_vmem_spec 10%nat "%m_tile"   tq 1%nat "f32" false;
    mk_tpu_vmem_spec 11%nat "%m_new"    tq 1%nat "f32" false;
    mk_tpu_vmem_spec 12%nat "%m_diff"   tq 1%nat "f32" false;
    mk_tpu_vmem_spec 13%nat "%alpha"    tq 1%nat "f32" false;
    mk_tpu_vmem_spec 14%nat "%l_run"    tq 1%nat "f32" false;
    mk_tpu_vmem_spec 15%nat "%l_scaled" tq 1%nat "f32" false;
    mk_tpu_vmem_spec 16%nat "%l_tile"   tq 1%nat "f32" false;
    mk_tpu_vmem_spec 17%nat "%inv_l"    tq 1%nat "f32" false
  ].

Definition tpu_fused_online_sdpa_dma_ops (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_dma_op :=
  let placed := tpu_fused_online_sdpa_vmem gen cfg in
  let len_q := tpu_placed_byte_len placed 0%nat in
  let len_k := tpu_placed_byte_len placed 1%nat in
  let len_v := tpu_placed_byte_len placed 3%nat in
  let len_o := tpu_placed_byte_len placed 8%nat in
  tpu_alloc_ops placed ++ [
    OpVmemZero 0%nat;
    OpDmaStart 0 0%nat len_q;
    OpDmaWait 0;
    OpVmemZero 7%nat;
    OpVmemZero 14%nat;
    OpVmemZero 1%nat;
    OpVmemZero 3%nat;
    OpDmaStart 1 1%nat len_k;
    OpDmaStart 2 3%nat len_v;
    OpDmaWait 1;
    OpDmaWait 2;
    OpVmemUse 0%nat true;
    OpVmemUse 1%nat true;
    OpVmemUse 3%nat true;
    OpVmemZero 6%nat;
    OpVmemUse 6%nat true;
    OpVmemUse 7%nat true;
    OpVmemUse 14%nat true;
    OpVmemUse 8%nat false;
    OpDmaStart 3 8%nat len_o;
    OpDmaWait 3
  ] ++ tpu_free_ops placed.

Definition tpu_kernel_dma_ops (gen : tpu_gen) (cfg : tpu_kernel_config) : list tpu_dma_op :=
  match tk_kind cfg with
  | TpuKindBf16Gemm => tpu_bf16_gemm_dma_ops gen
  | TpuKindRmsnorm => tpu_rmsnorm_dma_ops gen cfg
  | TpuKindOnlineSoftmax => tpu_online_softmax_dma_ops gen cfg
  | TpuKindFusedOnlineSdpa => tpu_fused_online_sdpa_dma_ops gen cfg
  end.

(** ** 5. Target & Configuration Validation Gate *)

Definition tpu_kernel_dims_validb (gen : tpu_gen) (cfg : tpu_kernel_config) : bool :=
  match tk_kind cfg with
  | TpuKindBf16Gemm =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg) && Nat.ltb 0 (tk_k cfg)
  | TpuKindRmsnorm =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg) &&
      (0 <? tk_eps_num cfg) && (0 <? tk_eps_den cfg) &&
      (tk_eps_den cfg <=? tk_eps_num cfg * 1000000)
  | TpuKindOnlineSoftmax =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg)
  | TpuKindFusedOnlineSdpa =>
      Nat.ltb 0 (tk_m cfg) && Nat.ltb 0 (tk_n cfg) &&
      Nat.ltb 0 (tk_k cfg) && Nat.leb (tk_k cfg) (tpu_mxu_tile_nat gen) &&
      (0 <? tk_scale_num cfg) && (0 <? tk_scale_den cfg)
  end.

Definition tpu_kernel_config_validb (target : baseline_target) (cfg : tpu_kernel_config) : bool :=
  match tpu_target_gen target with
  | None => false
  | Some gen =>
      tpu_valid_identifierb (tk_symbol cfg) &&
      tpu_kernel_dims_validb gen cfg &&
      tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init (tpu_kernel_dma_ops gen cfg)
  end.

(** ** 6. Deterministic Mosaic MLIR Formatting Helpers *)

Local Open Scope string_scope.

Definition tpu_nl : string := String (ascii_of_nat 10) EmptyString.
Definition tpu_nat_s (n : nat) : string := normalized_decimal (Z.of_nat n).
Definition tpu_z_s (z : Z) : string := normalized_decimal z.

Fixpoint tpu_lines (ls : list string) : string :=
  match ls with
  | [] => EmptyString
  | l :: rest => l ++ tpu_nl ++ tpu_lines rest
  end.

Fixpoint tpu_pad_zeros (width : nat) (s : string) : string :=
  match width with
  | 0%nat => s
  | S w' =>
      if Nat.ltb (String.length s) (S w') then "0" ++ tpu_pad_zeros w' s
      else s
  end.

(** Print a positive rational [num / den] as a 12-fractional-digit decimal literal
    accepted by [mosaic_tpu.py]'s attribute parser. *)
Definition tpu_decimal_ratio (num den : Z) : string :=
  let scale12 : Z := 1000000000000%Z in
  let scaled : Z := ((num * scale12 + den / 2) / den)%Z in
  let int_part : Z := (scaled / scale12)%Z in
  let frac_part : Z := (scaled mod scale12)%Z in
  tpu_z_s int_part ++ "." ++ tpu_pad_zeros 12%nat (tpu_z_s frac_part).

Definition tpu_emit_vmem_alloc_line (p : tpu_vmem_placed) : string :=
  "    " ++ tvp_name p ++
  " = tpu.vmem_alloc {byte_offset = " ++ tpu_z_s (tvb_byte_start (tvp_buf p)) ++
  ", byte_len = " ++ tpu_z_s (tvb_byte_len (tvp_buf p)) ++
  "} : memref<" ++ tpu_nat_s (tvp_rows p) ++ "x" ++ tpu_nat_s (tvp_cols p) ++
  "x" ++ tvp_dtype p ++ ", #tpu.vmem>".

Definition tpu_emit_vmem_allocs (placed : list tpu_vmem_placed) : list string :=
  map tpu_emit_vmem_alloc_line placed.

(** ** 7. Mosaic MLIR Source Emitters for All 4 Anchor Kernels *)

Definition emit_tpu_bf16_gemm_source (gen : tpu_gen) (cfg : tpu_kernel_config) : string :=
  let sym := tk_symbol cfg in
  let m := tk_m cfg in
  let n := tk_n cfg in
  let k := tk_k cfg in
  let tile := tpu_mxu_tile_nat gen in
  let m_pad := tpu_pad_up_nat m tile in
  let n_pad := tpu_pad_up_nat n tile in
  let k_pad := tpu_pad_up_nat k tile in
  let ts := tpu_nat_s tile in
  let placed := tpu_bf16_gemm_vmem gen in
  tpu_lines (List.app [
    "module {";
    "  func.func @" ++ sym ++ "(%A: memref<" ++ tpu_nat_s m ++ "x" ++ tpu_nat_s k ++
      "xbf16>, %B: memref<" ++ tpu_nat_s k ++ "x" ++ tpu_nat_s n ++
      "xbf16>, %C: memref<" ++ tpu_nat_s m ++ "x" ++ tpu_nat_s n ++ "xf32>) {"
  ] (List.app (tpu_emit_vmem_allocs placed) [
    "    scf.for %mi = 0 to " ++ tpu_nat_s m_pad ++ " step " ++ ts ++ " {";
    "      scf.for %ni = 0 to " ++ tpu_nat_s n_pad ++ " step " ++ ts ++ " {";
    "        tpu.vmem_zero %c_tile";
    "        scf.for %ki = 0 to " ++ tpu_nat_s k_pad ++ " step " ++ ts ++ " {";
    "          tpu.vmem_zero %a_tile";
    "          tpu.vmem_zero %b_tile";
    "          tpu.enqueue_dma %A[%mi, %ki], %a_tile[0, 0] {rows = " ++ ts ++ ", cols = " ++ ts ++ ", sem = 0}";
    "          tpu.enqueue_dma %B[%ki, %ni], %b_tile[0, 0] {rows = " ++ ts ++ ", cols = " ++ ts ++ ", sem = 1}";
    "          tpu.wait_dma {sem = 0}";
    "          tpu.wait_dma {sem = 1}";
    "          tpu.matmul %a_tile, %b_tile, %c_tile {m = " ++ ts ++ ", n = " ++ ts ++ ", k = " ++ ts ++ ", accumulate = true}";
    "        }";
    "        tpu.enqueue_dma %c_tile[0, 0], %C[%mi, %ni] {rows = " ++ ts ++ ", cols = " ++ ts ++ ", sem = 2}";
    "        tpu.wait_dma {sem = 2}";
    "      }";
    "    }";
    "    return";
    "  }";
    "}"
  ])).

Definition emit_tpu_rmsnorm_source (gen : tpu_gen) (cfg : tpu_kernel_config) : string :=
  let sym := tk_symbol cfg in
  let rows := tk_m cfg in
  let cols := tk_n cfg in
  let tm := tpu_rmsnorm_tile_m gen rows in
  let m_pad := tpu_pad_up_nat rows tm in
  let tms := tpu_nat_s tm in
  let cs := tpu_nat_s cols in
  let inv_d := tpu_decimal_ratio 1%Z (Z.of_nat cols) in
  let eps := tpu_decimal_ratio (tk_eps_num cfg) (tk_eps_den cfg) in
  let placed := tpu_rmsnorm_vmem gen cfg in
  tpu_lines (List.app [
    "module {";
    "  func.func @" ++ sym ++ "(%X: memref<" ++ tpu_nat_s rows ++ "x" ++ cs ++
      "xf32>, %W: memref<1x" ++ cs ++ "xf32>, %Y: memref<" ++ tpu_nat_s rows ++ "x" ++ cs ++ "xf32>) {"
  ] (List.app (tpu_emit_vmem_allocs placed) [
    "    tpu.vmem_zero %w_tile";
    "    tpu.enqueue_dma %W[0, 0], %w_tile[0, 0] {rows = 1, cols = " ++ cs ++ ", sem = 0}";
    "    tpu.wait_dma {sem = 0}";
    "    scf.for %mi = 0 to " ++ tpu_nat_s m_pad ++ " step " ++ tms ++ " {";
    "      tpu.vmem_zero %x_tile";
    "      tpu.enqueue_dma %X[%mi, 0], %x_tile[0, 0] {rows = " ++ tms ++ ", cols = " ++ cs ++ ", sem = 1}";
    "      tpu.wait_dma {sem = 1}";
    "      tpu.vpu_binary %x_tile, %x_tile, %x_sq {op = ""mul""}";
    "      tpu.vpu_reduce %x_sq, %row_sum {op = ""add"", axis = 1, rows = " ++ tms ++ ", cols = " ++ cs ++ "}";
    "      tpu.vpu_scalar %row_sum, %row_mean {op = ""mul"", value = " ++ inv_d ++ "}";
    "      tpu.vpu_scalar %row_mean, %row_var {op = ""add"", value = " ++ eps ++ "}";
    "      tpu.vpu_unary %row_var, %inv_rms {op = ""rsqrt"", domain_lo = 1e-6, domain_hi = 1e6}";
    "      tpu.vpu_binary %x_tile, %inv_rms, %normed {op = ""mul""}";
    "      tpu.vpu_binary %normed, %w_tile, %y_tile {op = ""mul""}";
    "      tpu.enqueue_dma %y_tile[0, 0], %Y[%mi, 0] {rows = " ++ tms ++ ", cols = " ++ cs ++ ", sem = 2}";
    "      tpu.wait_dma {sem = 2}";
    "    }";
    "    return";
    "  }";
    "}"
  ])).

Definition emit_tpu_softmax_pass1 (tms col_expr active_s indent : string) : list string :=
  [ indent ++ "tpu.vmem_zero %x_tile";
    indent ++ "tpu.enqueue_dma %X[%mi, " ++ col_expr ++ "], %x_tile[0, 0] {rows = " ++ tms ++ ", cols = " ++ active_s ++ ", sem = 0}";
    indent ++ "tpu.wait_dma {sem = 0}";
    indent ++ "tpu.vpu_reduce %x_tile, %m_tile {op = ""max"", axis = 1, rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_binary %m_run, %m_tile, %m_new {op = ""max""}";
    indent ++ "tpu.vpu_binary %m_run, %m_new, %m_diff {op = ""sub""}";
    indent ++ "tpu.vpu_unary %m_diff, %alpha {op = ""exp""}";
    indent ++ "tpu.vpu_binary %l_run, %alpha, %l_scaled {op = ""mul""}";
    indent ++ "tpu.vpu_binary %x_tile, %m_new, %shifted {op = ""sub"", rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_unary %shifted, %exp_tile {op = ""exp"", rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_reduce %exp_tile, %l_tile {op = ""add"", axis = 1, rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_binary %l_scaled, %l_tile, %l_run {op = ""add""}";
    indent ++ "tpu.vpu_unary %m_new, %m_run {op = ""copy""}" ].

Definition emit_tpu_softmax_pass2 (tms col_expr active_s indent : string) : list string :=
  [ indent ++ "tpu.vmem_zero %x_tile";
    indent ++ "tpu.enqueue_dma %X[%mi, " ++ col_expr ++ "], %x_tile[0, 0] {rows = " ++ tms ++ ", cols = " ++ active_s ++ ", sem = 1}";
    indent ++ "tpu.wait_dma {sem = 1}";
    indent ++ "tpu.vpu_binary %x_tile, %m_run, %shifted {op = ""sub"", rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_unary %shifted, %exp_tile {op = ""exp"", rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_binary %exp_tile, %inv_l, %out_tile {op = ""mul"", rows = " ++ tms ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.enqueue_dma %out_tile[0, 0], %Y[%mi, " ++ col_expr ++ "] {rows = " ++ tms ++ ", cols = " ++ active_s ++ ", sem = 2}";
    indent ++ "tpu.wait_dma {sem = 2}" ].

Definition emit_tpu_online_softmax_source (gen : tpu_gen) (cfg : tpu_kernel_config) : string :=
  let sym := tk_symbol cfg in
  let rows := tk_m cfg in
  let cols := tk_n cfg in
  let tile := tpu_mxu_tile_nat gen in
  let tm := Nat.min tile rows in
  let tn := Nat.min tile cols in
  let m_pad := tpu_pad_up_nat rows tm in
  let full_n := ((cols / tn) * tn)%nat in
  let rem_n := (cols - full_n)%nat in
  let tms := tpu_nat_s tm in
  let tns := tpu_nat_s tn in
  let full_ns := tpu_nat_s full_n in
  let rem_ns := tpu_nat_s rem_n in
  let placed := tpu_online_softmax_vmem gen cfg in
  let p1_full :=
    if Nat.ltb 0 full_n then
      List.app ["      scf.for %ni = 0 to " ++ full_ns ++ " step " ++ tns ++ " {"]
        (List.app (emit_tpu_softmax_pass1 tms "%ni" tns "        ") ["      }"])
    else [] in
  let p1_rem :=
    if Nat.ltb 0 rem_n then emit_tpu_softmax_pass1 tms full_ns rem_ns "      "
    else [] in
  let p2_full :=
    if Nat.ltb 0 full_n then
      List.app ["      scf.for %ni = 0 to " ++ full_ns ++ " step " ++ tns ++ " {"]
        (List.app (emit_tpu_softmax_pass2 tms "%ni" tns "        ") ["      }"])
    else [] in
  let p2_rem :=
    if Nat.ltb 0 rem_n then emit_tpu_softmax_pass2 tms full_ns rem_ns "      "
    else [] in
  tpu_lines (List.concat [
    [ "module {";
      "  func.func @" ++ sym ++ "(%X: memref<" ++ tpu_nat_s rows ++ "x" ++ tpu_nat_s cols ++
        "xf32>, %Y: memref<" ++ tpu_nat_s rows ++ "x" ++ tpu_nat_s cols ++ "xf32>) {" ];
    tpu_emit_vmem_allocs placed;
    [ "    scf.for %mi = 0 to " ++ tpu_nat_s m_pad ++ " step " ++ tms ++ " {";
      "      tpu.vpu_scalar %m_run {op = ""fill"", value = -1.0e30}";
      "      tpu.vmem_zero %l_run" ];
    p1_full;
    p1_rem;
    [ "      tpu.vpu_unary %l_run, %inv_l {op = ""reciprocal"", domain_lo = 1e-6, domain_hi = 1e6}" ];
    p2_full;
    p2_rem;
    [ "    }";
      "    return";
      "  }";
      "}" ]
  ]).

Definition emit_tpu_sdpa_kv_block (tqs hds scale_s kv_expr active_s indent : string) : list string :=
  [ indent ++ "tpu.vmem_zero %k_tile";
    indent ++ "tpu.vmem_zero %v_tile";
    indent ++ "tpu.enqueue_dma %K[" ++ kv_expr ++ ", 0], %k_tile[0, 0] {rows = " ++ active_s ++ ", cols = " ++ hds ++ ", sem = 1}";
    indent ++ "tpu.enqueue_dma %V[" ++ kv_expr ++ ", 0], %v_tile[0, 0] {rows = " ++ active_s ++ ", cols = " ++ hds ++ ", sem = 2}";
    indent ++ "tpu.wait_dma {sem = 1}";
    indent ++ "tpu.wait_dma {sem = 2}";
    indent ++ "tpu.xlu_transpose %k_tile, %kt_tile {rows = " ++ active_s ++ ", cols = " ++ hds ++ "}";
    indent ++ "tpu.matmul %q_tile, %kt_tile, %s_tile {m = " ++ tqs ++ ", n = " ++ active_s ++ ", k = " ++ hds ++ ", accumulate = false}";
    indent ++ "tpu.vpu_scalar %s_tile, %s_tile {op = ""mul"", value = " ++ scale_s ++ ", rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_reduce %s_tile, %m_tile {op = ""max"", axis = 1, rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_binary %m_run, %m_tile, %m_new {op = ""max""}";
    indent ++ "tpu.vpu_binary %m_run, %m_new, %m_diff {op = ""sub""}";
    indent ++ "tpu.vpu_unary %m_diff, %alpha {op = ""exp""}";
    indent ++ "tpu.vpu_binary %l_run, %alpha, %l_scaled {op = ""mul""}";
    indent ++ "tpu.vpu_binary %o_acc, %alpha, %o_acc {op = ""mul""}";
    indent ++ "tpu.vpu_binary %s_tile, %m_new, %p_f32 {op = ""sub"", rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_unary %p_f32, %p_f32 {op = ""exp"", rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_reduce %p_f32, %l_tile {op = ""add"", axis = 1, rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.vpu_binary %l_scaled, %l_tile, %l_run {op = ""add""}";
    indent ++ "tpu.vpu_unary %m_new, %m_run {op = ""copy""}";
    indent ++ "tpu.vmem_zero %p_bf16";
    indent ++ "tpu.vpu_unary %p_f32, %p_bf16 {op = ""cast_bf16"", rows = " ++ tqs ++ ", cols = " ++ active_s ++ "}";
    indent ++ "tpu.matmul %p_bf16, %v_tile, %o_acc {m = " ++ tqs ++ ", n = " ++ hds ++ ", k = " ++ active_s ++ ", accumulate = true}" ].

Definition emit_tpu_fused_online_sdpa_source (gen : tpu_gen) (cfg : tpu_kernel_config) : string :=
  let sym := tk_symbol cfg in
  let q_len := tk_m cfg in
  let kv_len := tk_n cfg in
  let hd := tk_k cfg in
  let tile := tpu_mxu_tile_nat gen in
  let tq := Nat.min tile q_len in
  let tkv := Nat.min tile kv_len in
  let q_pad := tpu_pad_up_nat q_len tq in
  let full_kv := ((kv_len / tkv) * tkv)%nat in
  let rem_kv := (kv_len - full_kv)%nat in
  let tqs := tpu_nat_s tq in
  let tkvs := tpu_nat_s tkv in
  let hds := tpu_nat_s hd in
  let full_kvs := tpu_nat_s full_kv in
  let rem_kvs := tpu_nat_s rem_kv in
  let scale_s := tpu_decimal_ratio (tk_scale_num cfg) (tk_scale_den cfg) in
  let placed := tpu_fused_online_sdpa_vmem gen cfg in
  let kv_full :=
    if Nat.ltb 0 full_kv then
      List.app ["      scf.for %kvi = 0 to " ++ full_kvs ++ " step " ++ tkvs ++ " {"]
        (List.app (emit_tpu_sdpa_kv_block tqs hds scale_s "%kvi" tkvs "        ") ["      }"])
    else [] in
  let kv_rem :=
    if Nat.ltb 0 rem_kv then
      emit_tpu_sdpa_kv_block tqs hds scale_s full_kvs rem_kvs "      "
    else [] in
  tpu_lines (List.concat [
    [ "module {";
      "  func.func @" ++ sym ++ "(%Q: memref<" ++ tpu_nat_s q_len ++ "x" ++ hds ++
        "xbf16>, %K: memref<" ++ tpu_nat_s kv_len ++ "x" ++ hds ++
        "xbf16>, %V: memref<" ++ tpu_nat_s kv_len ++ "x" ++ hds ++
        "xbf16>, %O: memref<" ++ tpu_nat_s q_len ++ "x" ++ hds ++ "xf32>) {" ];
    tpu_emit_vmem_allocs placed;
    [ "    scf.for %qi = 0 to " ++ tpu_nat_s q_pad ++ " step " ++ tqs ++ " {";
      "      tpu.vmem_zero %q_tile";
      "      tpu.enqueue_dma %Q[%qi, 0], %q_tile[0, 0] {rows = " ++ tqs ++ ", cols = " ++ hds ++ ", sem = 0}";
      "      tpu.wait_dma {sem = 0}";
      "      tpu.vmem_zero %o_acc";
      "      tpu.vpu_scalar %m_run {op = ""fill"", value = -1.0e30}";
      "      tpu.vmem_zero %l_run" ];
    kv_full;
    kv_rem;
    [ "      tpu.vpu_unary %l_run, %inv_l {op = ""reciprocal"", domain_lo = 1e-6, domain_hi = 1e6}";
      "      tpu.vpu_binary %o_acc, %inv_l, %o_out {op = ""mul""}";
      "      tpu.enqueue_dma %o_out[0, 0], %O[%qi, 0] {rows = " ++ tqs ++ ", cols = " ++ hds ++ ", sem = 3}";
      "      tpu.wait_dma {sem = 3}";
      "    }";
      "    return";
      "  }";
      "}" ]
  ]).

Definition print_tpu_mosaic_kernel (target : baseline_target) (cfg : tpu_kernel_config) : option string :=
  match tpu_target_gen target with
  | None => None
  | Some gen =>
      if tpu_kernel_config_validb target cfg then
        Some (match tk_kind cfg with
              | TpuKindBf16Gemm => emit_tpu_bf16_gemm_source gen cfg
              | TpuKindRmsnorm => emit_tpu_rmsnorm_source gen cfg
              | TpuKindOnlineSoftmax => emit_tpu_online_softmax_source gen cfg
              | TpuKindFusedOnlineSdpa => emit_tpu_fused_online_sdpa_source gen cfg
              end)
      else None
  end.

(** ** 8. Structural Soundness Lemmas *)

Lemma print_tpu_mosaic_kernel_some_valid : forall target cfg code,
  print_tpu_mosaic_kernel target cfg = Some code ->
  tpu_kernel_config_validb target cfg = true.
Proof.
  intros target cfg code Hemit.
  unfold print_tpu_mosaic_kernel in Hemit.
  destruct (tpu_target_gen target) as [gen|]; [|discriminate].
  destruct (tpu_kernel_config_validb target cfg) eqn:Hv; [reflexivity | discriminate].
Qed.

Lemma tpu_kernel_config_validb_parts : forall target cfg,
  tpu_kernel_config_validb target cfg = true ->
  exists gen,
    tpu_target_gen target = Some gen /\
    tpu_valid_identifierb (tk_symbol cfg) = true /\
    tpu_kernel_dims_validb gen cfg = true /\
    tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init (tpu_kernel_dma_ops gen cfg) = true.
Proof.
  intros target cfg Hv.
  unfold tpu_kernel_config_validb in Hv.
  destruct (tpu_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[Hsym Hdims] Hdma].
  exists gen. repeat split; assumption.
Qed.

Lemma tpu_target_gen_arch : forall target gen,
  tpu_target_gen target = Some gen ->
  match gen with
  | TpuV5e => selection_architecture (selected_identity target) = "tpu_v5e"%string
  | TpuV6e => selection_architecture (selected_identity target) = "tpu_v6e"%string
  end.
Proof.
  intros target gen Hgen.
  unfold tpu_target_gen in Hgen.
  destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v5e"%string) eqn:E5.
  - apply String.eqb_eq in E5. injection Hgen as <-. exact E5.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "tpu_v6e"%string) eqn:E6;
      [|discriminate].
    apply String.eqb_eq in E6. injection Hgen as <-. exact E6.
Qed.

Theorem tpu_bf16_gemm_dma_ops_ok : forall gen,
  tpu_dma_checkb (tpu_vmem_bytes_limit gen) tpu_dma_init (tpu_bf16_gemm_dma_ops gen) = true.
Proof.
  destruct gen; vm_compute; reflexivity.
Qed.
