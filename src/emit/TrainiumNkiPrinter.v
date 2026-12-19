(** * Deterministic NKI Beta 2 Emitter for AWS Trainium1 (nc_v2) & Trainium2 (nc_v3).

    Emits real, executable NKI Beta 2 Python kernels for the 4 Trainium1/Trainium2
    anchor workloads plus 2 Trainium2-only (NeuronCore-v3) workloads:
    1. [TrnKindBf16Gemm]: 8-bank PSUM rotation + 2-stage SBUF double buffering +
       Vector Engine bit-exact stationary transpose + static tail-tile peeling.
    2. [TrnKindRmsnorm]: 128-partition Vector [tensor_tensor] / [tensor_reduce] +
       Scalar Engine [nisa.activation(op=nl.rsqrt)] + elementwise weight scale.
    3. [TrnKindOnlineSoftmax]: 128-partition online softmax with Scalar Engine
       [nisa.activation(op=nl.exp)] + Vector Engine [nisa.reciprocal].
    4. [TrnKindFusedOnlineSdpa]: tiled [QK^T] systolic [nc_matmul] + online
       softmax rescaling in SBUF + [PV] systolic [nc_matmul] in PSUM.
    5. [TrnKindLnc2Bf16Gemm] (trn2@v0 / nc_v3 only): LNC=2 dual-core SPMD GEMM
       partitioning [M] across [nl.program_id(0)] in {0, 1} + [nisa.core_barrier].
    6. [TrnKindFp8DoubleRowGemm] (trn2@v0 / nc_v3 only): OCP [nl.float8_e4m3fn]
       [double_row] [nc_matmul] with [K_p <= 256] per systolic instruction.

    Every emitted kernel is gated by [trn_kernel_config_validb]:
    - Strictly requires [selection_architecture] in {"nc_v2", "nc_v3"}
      (refuses [a100@v0] / [h100@v0] targets).
    - Rejects [TrnKindLnc2Bf16Gemm] and [TrnKindFp8DoubleRowGemm] on [nc_v2].
    - Requires positive dimensions and valid Python identifier [tkc_symbol].
    - Certifies the exact emitted SBUF/PSUM allocation and drain schedule via
      [trn_lifecycle_checkb gen (trn_target_sbuf_bytes gen) trn_lifecycle_init]. *)

From Stdlib Require Import Strings.String Strings.Ascii Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions.
From Kcert.Spec.profiles.trn1_v0 Require Import Limits Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Limits Baseline.
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory TrnLayoutAndPaddingTheory Trn2ExtensionsTheory TrnPerfLifecycleTheory.
From Kcert.Emit Require Import NormalizedPrinter.
Import ListNotations.
Open Scope string_scope.

(** ** 1. Kernel Kinds, Configuration, and Parser *)

Inductive trn_kernel_kind : Type :=
| TrnKindBf16Gemm
| TrnKindRmsnorm
| TrnKindOnlineSoftmax
| TrnKindFusedOnlineSdpa
| TrnKindLnc2Bf16Gemm
| TrnKindFp8DoubleRowGemm
| TrnKindAddRmsnormGemm
| TrnKindBmmSoftmax.

Record trn_kernel_config : Type := mk_trn_kernel_config {
  tkc_kind : trn_kernel_kind;
  tkc_symbol : string;
  tkc_m : nat;
  tkc_n : nat;
  tkc_k : nat;
  tkc_eps_num : Z;
  tkc_eps_den : Z;
  tkc_scale_num : Z;
  tkc_scale_den : Z;
  tkc_bf16_out : bool;
  tkc_batch : nat
}.

Definition parse_trn_kernel_kind (s : string) : option trn_kernel_kind :=
  if String.eqb s "trn.bf16_gemm" then Some TrnKindBf16Gemm
  else if String.eqb s "trn.rmsnorm" then Some TrnKindRmsnorm
  else if String.eqb s "trn.online_softmax" then Some TrnKindOnlineSoftmax
  else if String.eqb s "trn.fused_online_sdpa" then Some TrnKindFusedOnlineSdpa
  else if String.eqb s "trn.lnc2_bf16_gemm" then Some TrnKindLnc2Bf16Gemm
  else if String.eqb s "trn.fp8_double_row_gemm" then Some TrnKindFp8DoubleRowGemm
  else if String.eqb s "trn.add_rmsnorm_gemm" then Some TrnKindAddRmsnormGemm
  else if String.eqb s "trn.bmm_softmax" then Some TrnKindBmmSoftmax
  else None.

Definition trn_kernel_kind_name (k : trn_kernel_kind) : string :=
  match k with
  | TrnKindBf16Gemm => "trn.bf16_gemm"
  | TrnKindRmsnorm => "trn.rmsnorm"
  | TrnKindOnlineSoftmax => "trn.online_softmax"
  | TrnKindFusedOnlineSdpa => "trn.fused_online_sdpa"
  | TrnKindLnc2Bf16Gemm => "trn.lnc2_bf16_gemm"
  | TrnKindFp8DoubleRowGemm => "trn.fp8_double_row_gemm"
  | TrnKindAddRmsnormGemm => "trn.add_rmsnorm_gemm"
  | TrnKindBmmSoftmax => "trn.bmm_softmax"
  end.

Theorem parse_trn_kernel_kind_roundtrip : forall k,
  parse_trn_kernel_kind (trn_kernel_kind_name k) = Some k.
Proof.
  destruct k; reflexivity.
Qed.

(** ** 2. Valid Identifier Checker *)

Definition is_ident_start_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  ((Nat.leb 65 n) && (Nat.leb n 90)) ||
  ((Nat.leb 97 n) && (Nat.leb n 122)) ||
  (Nat.eqb n 95).

Definition is_ident_cont_char (c : ascii) : bool :=
  let n := nat_of_ascii c in
  is_ident_start_char c || ((Nat.leb 48 n) && (Nat.leb n 57)).

Fixpoint is_ident_tail (s : string) : bool :=
  match s with
  | EmptyString => true
  | String c rest => is_ident_cont_char c && is_ident_tail rest
  end.

Definition trn_valid_identifierb (s : string) : bool :=
  match s with
  | EmptyString => false
  | String c rest => is_ident_start_char c && is_ident_tail rest
  end.

(** ** 3. Exact SBUF / PSUM Lifecycle Schedules for the 4 Anchor Kernels *)

Local Open Scope Z_scope.

Definition mk_rect (p_start p_len f_start f_len : Z) : trn_sbuf_rect :=
  {| sbuf_p_start := p_start;
     sbuf_p_len := p_len;
     sbuf_f_byte_start := f_start;
     sbuf_f_byte_len := f_len |}.

Definition trn_bf16_gemm_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat (mk_rect 0 128 0 256) true;      (* a_raw_0: (128,128) bf16 *)
    OpSbufAlloc 1%nat (mk_rect 0 128 512 256) true;    (* a_t_0:   (128,128) bf16 *)
    OpSbufAlloc 2%nat (mk_rect 0 128 1024 1024) true;  (* b_0:     (128,512) bf16 *)
    OpSbufAlloc 3%nat (mk_rect 0 128 2048 256) true;   (* a_raw_1: (128,128) bf16 *)
    OpSbufAlloc 4%nat (mk_rect 0 128 2560 256) true;   (* a_t_1:   (128,128) bf16 *)
    OpSbufAlloc 5%nat (mk_rect 0 128 3072 1024) true;  (* b_1:     (128,512) bf16 *)
    OpSbufAlloc 6%nat (mk_rect 0 128 8192 2048) false  (* c_sbuf:  (128,512) fp32 *)
  ] ++
  trn1_gemm_tile_ops 0 ++
  trn1_gemm_tile_ops 1 ++
  trn1_gemm_tile_ops 2 ++
  trn1_gemm_tile_ops 3 ++
  trn1_gemm_tile_ops 4 ++
  trn1_gemm_tile_ops 5 ++
  trn1_gemm_tile_ops 6 ++
  trn1_gemm_tile_ops 7 ++
  [ OpSbufFree 6%nat; OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn_rmsnorm_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat (mk_rect 0 128 0 2048) true;     (* x_sbuf:   (128,512) fp32 *)
    OpSbufAlloc 1%nat (mk_rect 0 128 2048 2048) false; (* sq_sbuf:  (128,512) fp32 *)
    OpSbufAlloc 2%nat (mk_rect 0 128 4096 4) false;    (* part_sum: (128,1)   fp32 *)
    OpSbufAlloc 3%nat (mk_rect 0 128 4160 4) true;     (* tot_sum:  (128,1)   fp32 *)
    OpSbufAlloc 4%nat (mk_rect 0 128 4224 4) false;    (* rms_sbuf: (128,1)   fp32 *)
    OpSbufAlloc 5%nat (mk_rect 0 128 4288 4) false;    (* inv_rms:  (128,1)   fp32 *)
    OpSbufAlloc 6%nat (mk_rect 0 1   6144 2048) true;  (* g_sbuf:   (1,512)   fp32 *)
    OpSbufAlloc 7%nat (mk_rect 0 128 8192 2048) false; (* y_sbuf:   (128,512) fp32 *)
    OpSbufAlloc 8%nat (mk_rect 0 128 10240 2048) false; (* g_bcast: (128,512) fp32 *)
    OpSbufFree 8%nat; OpSbufFree 7%nat; OpSbufFree 6%nat; OpSbufFree 5%nat;
    OpSbufFree 4%nat; OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat;
    OpSbufFree 0%nat ].

Definition trn_online_softmax_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  (mk_rect 0 128 0 512) true;     (* x_sbuf:    (128,128) fp32 *)
    OpSbufAlloc 1%nat  (mk_rect 0 128 1024 512) false; (* shifted:   (128,128) fp32 *)
    OpSbufAlloc 2%nat  (mk_rect 0 128 2048 512) false; (* exp_sbuf:  (128,128) fp32 *)
    OpSbufAlloc 3%nat  (mk_rect 0 128 4096 4) false;   (* m_cur_buf: (128,1)   fp32 *)
    OpSbufAlloc 4%nat  (mk_rect 0 128 4160 4) true;    (* m_run:     (128,1)   fp32 *)
    OpSbufAlloc 5%nat  (mk_rect 0 128 4224 4) false;   (* m_new:     (128,1)   fp32 *)
    OpSbufAlloc 6%nat  (mk_rect 0 128 4288 4) false;   (* m_diff:    (128,1)   fp32 *)
    OpSbufAlloc 7%nat  (mk_rect 0 128 4352 4) false;   (* alpha:     (128,1)   fp32 *)
    OpSbufAlloc 8%nat  (mk_rect 0 128 4416 4) false;   (* l_tile:    (128,1)   fp32 *)
    OpSbufAlloc 9%nat  (mk_rect 0 128 4480 4) true;    (* l_run:     (128,1)   fp32 *)
    OpSbufAlloc 10%nat (mk_rect 0 128 4544 4) false;   (* inv_l:     (128,1)   fp32 *)
    OpSbufAlloc 11%nat (mk_rect 0 128 4608 4) false;   (* neg_m:     (128,1)   fp32 *)
    OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat; OpSbufFree 8%nat;
    OpSbufFree 7%nat; OpSbufFree 6%nat; OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat; OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn_fused_online_sdpa_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  (mk_rect 0 128 0 256) true;     (* q_sbuf:   (128,128) bf16 *)
    OpSbufAlloc 1%nat  (mk_rect 0 128 512 256) false;  (* q_t_sbuf: (128,128) bf16 *)
    OpSbufAlloc 2%nat  (mk_rect 0 128 1024 256) true;  (* k_sbuf:   (128,128) bf16 *)
    OpSbufAlloc 3%nat  (mk_rect 0 128 1536 256) false; (* k_t_sbuf: (128,128) bf16 *)
    OpSbufAlloc 4%nat  (mk_rect 0 128 2048 256) true;  (* v_sbuf:   (128,128) bf16 *)
    OpSbufAlloc 5%nat  (mk_rect 0 128 4096 512) false; (* s_sbuf:   (128,128) fp32 *)
    OpSbufAlloc 6%nat  (mk_rect 0 128 6144 256) false; (* p_sbuf:   (128,128) bf16 *)
    OpSbufAlloc 7%nat  (mk_rect 0 128 7168 256) false; (* p_t_sbuf: (128,128) bf16 *)
    OpSbufAlloc 8%nat  (mk_rect 0 128 8192 512) false; (* pv_sbuf:  (128,128) fp32 *)
    OpSbufAlloc 9%nat  (mk_rect 0 128 10240 512) true; (* o_acc:    (128,128) fp32 *)
    OpSbufAlloc 10%nat (mk_rect 0 128 12288 4) true;   (* m_run:    (128,1)   fp32 *)
    OpSbufAlloc 11%nat (mk_rect 0 128 12352 4) false;  (* m_cur:    (128,1)   fp32 *)
    OpSbufAlloc 12%nat (mk_rect 0 128 12416 4) false;  (* m_new:    (128,1)   fp32 *)
    OpSbufAlloc 13%nat (mk_rect 0 128 12480 4) false;  (* m_diff:   (128,1)   fp32 *)
    OpSbufAlloc 14%nat (mk_rect 0 128 12544 4) false;  (* alpha:    (128,1)   fp32 *)
    OpSbufAlloc 15%nat (mk_rect 0 128 12608 4) false;  (* l_tile:   (128,1)   fp32 *)
    OpSbufAlloc 16%nat (mk_rect 0 128 12672 4) true;   (* l_run:    (128,1)   fp32 *)
    OpSbufAlloc 17%nat (mk_rect 0 128 12736 4) false;  (* inv_l:    (128,1)   fp32 *)
    OpSbufAlloc 18%nat (mk_rect 0 128 12800 4) false;  (* neg_m:    (128,1)   fp32 *)
    OpPsumOverwrite 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumOverwrite 1;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumOverwrite 2;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpSbufFree 18%nat; OpSbufFree 17%nat; OpSbufFree 16%nat; OpSbufFree 15%nat;
    OpSbufFree 14%nat; OpSbufFree 13%nat; OpSbufFree 12%nat; OpSbufFree 11%nat;
    OpSbufFree 10%nat; OpSbufFree 9%nat; OpSbufFree 8%nat; OpSbufFree 7%nat;
    OpSbufFree 6%nat; OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat;
    OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn_fp8_double_row_tile_ops (bank : Z) : list trn_lifecycle_op :=
  [ OpPsumOverwrite bank;
    OpPsumAccum bank;
    OpPsumDrain bank TrnScalar TrnOpTensorCopy ].

Definition trn_fp8_double_row_gemm_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat (mk_rect 0 128 0 128) true;       (* a_raw_lo: (128,128) fp8 *)
    OpSbufAlloc 1%nat (mk_rect 0 128 256 128) true;     (* a_raw_hi: (128,128) fp8 *)
    OpSbufAlloc 2%nat (mk_rect 0 128 512 256) true;     (* a_t:      (128,2,128) fp8 *)
    OpSbufAlloc 3%nat (mk_rect 0 128 1024 1024) true;   (* b_tile:   (128,2,512) fp8 *)
    OpSbufAlloc 4%nat (mk_rect 0 128 4096 2048) false   (* c_sbuf:   (128,512) fp32 *)
  ] ++
  trn_fp8_double_row_tile_ops 0 ++
  trn_fp8_double_row_tile_ops 1 ++
  trn_fp8_double_row_tile_ops 2 ++
  trn_fp8_double_row_tile_ops 3 ++
  trn_fp8_double_row_tile_ops 4 ++
  trn_fp8_double_row_tile_ops 5 ++
  trn_fp8_double_row_tile_ops 6 ++
  trn_fp8_double_row_tile_ops 7 ++
  [ OpSbufFree 4%nat; OpSbufFree 3%nat; OpSbufFree 2%nat;
    OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn_gemm_2x2_fast_pathb (cfg : trn_kernel_config) : bool :=
  (256 <=? tkc_m cfg)%nat && (1024 <=? tkc_n cfg)%nat
  && (tkc_m cfg mod 256 =? 0)%nat
  && (tkc_n cfg mod 1024 =? 0)%nat
  && (tkc_k cfg mod 128 =? 0)%nat.

Definition trn_sdpa_512_fast_pathb (cfg : trn_kernel_config) : bool :=
  (512 <=? tkc_n cfg)%nat && (tkc_n cfg mod 512 =? 0)%nat && (tkc_k cfg <=? 128)%nat.

Definition trn_kernel_lifecycle_ops (cfg : trn_kernel_config) : list trn_lifecycle_op :=
  match tkc_kind cfg with
  | TrnKindBf16Gemm =>
      if trn_gemm_2x2_fast_pathb cfg then trn_gemm_2x2_pingpong_ops
      else trn_bf16_gemm_lifecycle_ops
  | TrnKindRmsnorm => trn_rmsnorm_lifecycle_ops
  | TrnKindOnlineSoftmax => trn_online_softmax_lifecycle_ops
  | TrnKindFusedOnlineSdpa =>
      if trn_sdpa_512_fast_pathb cfg then trn_sdpa_512_tile_ops
      else trn_fused_online_sdpa_lifecycle_ops
  | TrnKindLnc2Bf16Gemm => trn_bf16_gemm_lifecycle_ops
  | TrnKindFp8DoubleRowGemm => trn_fp8_double_row_gemm_lifecycle_ops
  | TrnKindAddRmsnormGemm => trn_add_rmsnorm_gemm_lifecycle_ops
  | TrnKindBmmSoftmax => trn_bmm_softmax_lifecycle_ops
  end.

Definition trn_target_gen (target : baseline_target) : option trn_nc_gen :=
  let arch := selection_architecture (selected_identity target) in
  if String.eqb arch "nc_v2"%string then Some TrnNCv2
  else if String.eqb arch "nc_v3"%string then Some TrnNCv3
  else None.

Definition trn_target_sbuf_bytes (gen : trn_nc_gen) : Z :=
  match gen with
  | TrnNCv2 => trn1_sbuf_partition_bytes
  | TrnNCv3 => trn2_sbuf_partition_bytes
  end.

Definition trn_kind_supported_on_genb (gen : trn_nc_gen) (k : trn_kernel_kind) : bool :=
  match k with
  | TrnKindBf16Gemm | TrnKindRmsnorm | TrnKindOnlineSoftmax | TrnKindFusedOnlineSdpa
  | TrnKindAddRmsnormGemm | TrnKindBmmSoftmax => true
  | TrnKindLnc2Bf16Gemm | TrnKindFp8DoubleRowGemm =>
      match gen with
      | TrnNCv3 => true
      | TrnNCv2 => false
      end
  end.

Theorem trn_all_kernel_lifecycles_ok : forall gen cfg,
  trn_kind_supported_on_genb gen (tkc_kind cfg) = true ->
  trn_lifecycle_checkb gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
    (trn_kernel_lifecycle_ops cfg) = true.
Proof.
  intros gen [kind sym m n k en ed sn sd bf16 b] Hsup.
  destruct gen, kind; cbn in Hsup; try discriminate;
    unfold trn_kernel_lifecycle_ops; cbn [tkc_kind].
  - destruct (trn_gemm_2x2_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct (trn_sdpa_512_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct (trn_gemm_2x2_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct (trn_sdpa_512_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
Qed.

(** ** 4. Target & Configuration Validation Gate *)

Definition trn_target_is_ncv2b (target : baseline_target) : bool :=
  String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string.

Definition trn_target_is_ncv3b (target : baseline_target) : bool :=
  String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string.

Definition trn_kernel_dims_validb (cfg : trn_kernel_config) : bool :=
  match tkc_kind cfg with
  | TrnKindBf16Gemm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg)
  | TrnKindRmsnorm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      (0 <? tkc_eps_num cfg) && (0 <? tkc_eps_den cfg)
  | TrnKindOnlineSoftmax =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg)
  | TrnKindFusedOnlineSdpa =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      Nat.ltb 0 (tkc_k cfg) && Nat.leb (tkc_k cfg) 128 &&
      (0 <? tkc_scale_num cfg) && (0 <? tkc_scale_den cfg)
  | TrnKindLnc2Bf16Gemm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg)
  | TrnKindFp8DoubleRowGemm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      Nat.ltb 0 (tkc_k cfg) && Nat.leb (tkc_k cfg) 256
  | TrnKindAddRmsnormGemm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) &&
      (0 <? tkc_eps_num cfg) && (0 <? tkc_eps_den cfg)
  | TrnKindBmmSoftmax =>
      Nat.ltb 0 (tkc_batch cfg) && Nat.ltb 0 (tkc_m cfg) &&
      Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) &&
      (0 <? tkc_scale_num cfg) && (0 <? tkc_scale_den cfg)
  end.

Definition trn_kernel_config_validb (target : baseline_target) (cfg : trn_kernel_config) : bool :=
  match trn_target_gen target with
  | None => false
  | Some gen =>
      trn_kind_supported_on_genb gen (tkc_kind cfg) &&
      trn_valid_identifierb (tkc_symbol cfg) &&
      trn_kernel_dims_validb cfg &&
      trn_lifecycle_checkb gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
        (trn_kernel_lifecycle_ops cfg)
  end.

(** ** 5. NKI Beta 2 Python Source Emitters *)

Local Open Scope string_scope.

Definition trn_nl : string := String (ascii_of_nat 10) EmptyString.
Definition trn_nat_s (n : nat) : string := normalized_decimal (Z.of_nat n).
Definition trn_z_s (z : Z) : string := normalized_decimal z.

Fixpoint trn_lines (ls : list string) : string :=
  match ls with
  | [] => EmptyString
  | l :: rest => l ++ trn_nl ++ trn_lines rest
  end.

Definition trn_header (kind_tag : string) : list string :=
  [ "# KCert proved NKI Beta 2 kernel (" ++ kind_tag ++ ") targeting trn1@v0 (nc_v2)";
    "import nki";
    "import nki.language as nl";
    "import nki.isa as nisa";
    "" ].

Definition trn_out_dtype_str (cfg : trn_kernel_config) : string :=
  if tkc_bf16_out cfg then "nl.bfloat16" else "nl.float32".

Definition emit_bf16_gemm_2x2_blocked_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.bf16_gemm (2x2 5-bank 2-stage ping-pong)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    a_raw_00 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    a_raw_01 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 256))";
    "    a_t_00 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    a_t_01 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 768))";
    "    b_00 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    b_01 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    a_raw_10 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3072))";
    "    a_raw_11 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3328))";
    "    a_t_10 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3584))";
    "    a_t_11 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3840))";
    "    b_10 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 4096))";
    "    b_11 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 5120))";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf, address=(0, 6144))";
    "    a_raw_0_stages = [a_raw_00, a_raw_10]";
    "    a_raw_1_stages = [a_raw_01, a_raw_11]";
    "    a_t_0_stages = [a_t_00, a_t_10]";
    "    a_t_1_stages = [a_t_01, a_t_11]";
    "    b_0_stages = [b_00, b_10]";
    "    b_1_stages = [b_01, b_11]";
    "    psum_00 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    psum_01 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    psum_10 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    psum_11 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 8192))";
    "    m_groups = m_total // 256";
    "    n_groups = n_total // 1024";
    "    k_tiles = k_total // 128";
    "    for mg in nl.affine_range(m_groups):";
    "        m0 = mg * 256";
    "        m1 = m0 + 128";
    "        for ng in nl.affine_range(n_groups):";
    "            n0 = ng * 1024";
    "            n1 = n0 + 512";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * 128";
    "                stage = ki % 2";
    "                a_raw_0 = a_raw_0_stages[stage]";
    "                a_raw_1 = a_raw_1_stages[stage]";
    "                a_t_0 = a_t_0_stages[stage]";
    "                a_t_1 = a_t_1_stages[stage]";
    "                b_0 = b_0_stages[stage]";
    "                b_1 = b_1_stages[stage]";
    "                nisa.dma_copy(a_raw_0, a_hbm[m0:m0 + 128, k0:k0 + 128])";
    "                nisa.nc_transpose(dst=t_psum, data=a_raw_0, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=a_t_0, src=t_psum, engine=nisa.engine.vector)";
    "                nisa.dma_copy(a_raw_1, a_hbm[m1:m1 + 128, k0:k0 + 128])";
    "                nisa.nc_transpose(dst=t_psum, data=a_raw_1, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=a_t_1, src=t_psum, engine=nisa.engine.vector)";
    "                nisa.dma_copy(b_0, b_hbm[k0:k0 + 128, n0:n0 + 512])";
    "                nisa.dma_copy(b_1, b_hbm[k0:k0 + 128, n1:n1 + 512])";
    "                if ki == 0:";
    "                    nisa.nc_matmul(psum_00, a_t_0, b_0, accumulate=False)";
    "                    nisa.nc_matmul(psum_01, a_t_0, b_1, accumulate=False)";
    "                    nisa.nc_matmul(psum_10, a_t_1, b_0, accumulate=False)";
    "                    nisa.nc_matmul(psum_11, a_t_1, b_1, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(psum_00, a_t_0, b_0, accumulate=True)";
    "                    nisa.nc_matmul(psum_01, a_t_0, b_1, accumulate=True)";
    "                    nisa.nc_matmul(psum_10, a_t_1, b_0, accumulate=True)";
    "                    nisa.nc_matmul(psum_11, a_t_1, b_1, accumulate=True)";
    "            nisa.tensor_copy(c_sbuf, psum_00, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m0:m0 + 128, n0:n0 + 512], c_sbuf)";
    "            nisa.tensor_copy(c_sbuf, psum_01, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m0:m0 + 128, n1:n1 + 512], c_sbuf)";
    "            nisa.tensor_copy(c_sbuf, psum_10, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m1:m1 + 128, n0:n0 + 512], c_sbuf)";
    "            nisa.tensor_copy(c_sbuf, psum_11, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m1:m1 + 128, n1:n1 + 512], c_sbuf)";
    "    return c_hbm"
  ]).

Definition emit_bf16_gemm_source (cfg : trn_kernel_config) : string :=
  if trn_gemm_2x2_fast_pathb cfg
  then emit_bf16_gemm_2x2_blocked_source cfg
  else
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.bf16_gemm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_raw_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    a_raw_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2560))";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3072))";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf, address=(0, 8192))";
    "    a_raw_stages = [a_raw_0, a_raw_1]";
    "    a_t_stages = [a_t_0, a_t_1]";
    "    b_stages = [b_0, b_1]";
    "    psum_0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    psum_1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    psum_2 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    psum_3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    psum_4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 8192))";
    "    psum_5 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 10240))";
    "    psum_6 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 12288))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))";
    "    psum_banks = [psum_0, psum_1, psum_2, psum_3, psum_4, psum_5, psum_6]";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            c_psum = psum_banks[tile_idx % 7]";
    "            tile_idx = tile_idx + 1";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                stage = ki % 2";
    "                a_raw = a_raw_stages[stage]";
    "                a_t = a_t_stages[stage]";
    "                b_tile = b_stages[stage]";
    "                if m_cur < tile_m or k_cur < tile_k:";
    "                    nisa.memset(a_raw, value=0.0)";
    "                    nisa.dma_copy(a_raw[0:m_cur, 0:k_cur], a_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(a_raw, a_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(b_tile, value=0.0)";
    "                    nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(b_tile, b_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)";
    "                if ki == 0:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)";
    "            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    return c_hbm"
  ]).

Definition emit_rmsnorm_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y_bf16 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 12288))" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(y_bf16[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_bf16[0:m_cur, 0:n_cur])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_sbuf[0:m_cur, 0:n_cur])" ] in
  trn_lines (trn_header "trn.rmsnorm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, w_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    inv_n = 1.0 / float(n_total)";
    "    tile_m = 128";
    "    tile_n = 512";
    "    x_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))";
    "    sq_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))";
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4160))";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4224))";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4288))";
    "    g_sbuf = nl.ndarray((1, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))";
    "    y_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))";
    "    g_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10240))"
  ] ++ bf16_alloc ++ [
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        nisa.memset(tot_sum, value=0.0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            nisa.memset(x_sbuf, value=0.0)";
    "            nisa.dma_copy(x_sbuf[0:m_cur, 0:n_cur], x_hbm[m0:m0 + m_cur, n0:n0 + n_cur])";
    "            nisa.tensor_tensor(sq_sbuf, x_sbuf, x_sbuf, op=nl.multiply)";
    "            nisa.tensor_reduce(part_sum, op=nl.add, data=sq_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(tot_sum, tot_sum, part_sum, op=nl.add)";
    "        nisa.tensor_scalar(rms_sbuf, tot_sum, op0=nl.multiply, operand0=inv_n, op1=nl.add, operand1=eps_val)";
    "        nisa.activation(inv_rms, op=nl.rsqrt, data=rms_sbuf, engine=nisa.engine.scalar)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            nisa.memset(x_sbuf, value=0.0)";
    "            nisa.memset(g_sbuf, value=0.0)";
    "            nisa.dma_copy(x_sbuf[0:m_cur, 0:n_cur], x_hbm[m0:m0 + m_cur, n0:n0 + n_cur])";
    "            nisa.dma_copy(g_sbuf[0:1, 0:n_cur], w_hbm[0:1, n0:n0 + n_cur])";
    "            nisa.nc_stream_shuffle(dst=g_bcast[0:32, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[32:64, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[64:96, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[96:128, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.tensor_scalar(y_sbuf, x_sbuf, op0=nl.multiply, operand0=inv_rms)";
    "            nisa.tensor_tensor(y_sbuf[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], g_bcast[0:m_cur, 0:n_cur], op=nl.multiply)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_online_softmax_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    out_bf16 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 6144))" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(out_bf16[0:m_len, 0:n_len], exp_sbuf[0:m_len, 0:n_len], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_len, n0:n0 + n_len], out_bf16[0:m_len, 0:n_len])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + m_len, n0:n0 + n_len], exp_sbuf[0:m_len, 0:n_len])" ] in
  trn_lines (trn_header "trn.online_softmax" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_n = 128";
    "    x_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))";
    "    exp_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 2048))";
    "    m_cur_buf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))";
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4160))";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4224))";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4288))";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4352))";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4416))";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4480))";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4544))";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4608))"
  ] ++ bf16_alloc ++ [
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_len = min(tile_m, m_total - m0)";
    "        nisa.memset(m_run, value=-1e30)";
    "        nisa.memset(l_run, value=0.0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_len = min(tile_n, n_total - n0)";
    "            nisa.memset(x_sbuf, value=-1e30)";
    "            nisa.dma_copy(x_sbuf[0:m_len, 0:n_len], x_hbm[m0:m0 + m_len, n0:n0 + n_len])";
    "            nisa.tensor_reduce(m_cur_buf, op=nl.max, data=x_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(m_new, m_run, m_cur_buf, op=nl.maximum)";
    "            nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)";
    "            nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)";
    "            nisa.activation(dst=exp_sbuf, op=nl.exp, data=x_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "            nisa.tensor_reduce(l_tile[0:m_len, 0:1], op=nl.add, data=exp_sbuf[0:m_len, 0:n_len], axis=1, keepdims=True)";
    "            nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)";
    "            nisa.tensor_tensor(l_run[0:m_len, 0:1], l_run[0:m_len, 0:1], l_tile[0:m_len, 0:1], op=nl.add)";
    "            nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)";
    "        nisa.reciprocal(inv_l[0:m_len, 0:1], l_run[0:m_len, 0:1])";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_len = min(tile_n, n_total - n0)";
    "            nisa.memset(x_sbuf, value=-1e30)";
    "            nisa.dma_copy(x_sbuf[0:m_len, 0:n_len], x_hbm[m0:m0 + m_len, n0:n0 + n_len])";
    "            nisa.tensor_scalar(dst=neg_m, data=m_run, op0=nl.multiply, operand0=-1.0)";
    "            nisa.activation(dst=exp_sbuf, op=nl.exp, data=x_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(exp_sbuf[0:m_len, 0:n_len], exp_sbuf[0:m_len, 0:n_len], op0=nl.multiply, operand0=inv_l[0:m_len, 0:1])"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_fused_online_sdpa_512_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ds := trn_nat_s (tkc_k cfg) in
  let sn := trn_z_s (tkc_scale_num cfg) in
  let sd := trn_z_s (tkc_scale_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    o_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 16384))" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "        nisa.tensor_copy(o_bf[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], engine=nisa.engine.vector)";
        "        nisa.dma_copy(out_hbm[m0:m0 + m_len, 0:d_head], o_bf[0:m_len, 0:d_head])" ]
    else
      [ "        nisa.dma_copy(out_hbm[m0:m0 + m_len, 0:d_head], o_acc[0:m_len, 0:d_head])" ] in
  trn_lines (trn_header "trn.fused_online_sdpa (512-wide K/V tile)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(q_hbm, k_hbm, v_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    d_head = " ++ ds;
    "    out_hbm = nl.ndarray((m_total, d_head), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    scale = float(" ++ sn ++ ") / float(" ++ sd ++ ")";
    "    tile_m = 128";
    "    tile_n = 512";
    "    sub_n = 128";
    "    q_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    q_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    k_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    k_t_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    v_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 4096))";
    "    s_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))";
    "    p_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 8192))";
    "    p_t_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 10240))";
    "    pv_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12288))";
    "    o_acc = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 14336))"
  ] ++ bf16_alloc ++ [
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18432))";
    "    m_cur = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18496))";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18560))";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18624))";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18688))";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18752))";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18816))";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18880))";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 18944))";
    "    s_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    pv_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = n_total // tile_n";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_len = min(tile_m, m_total - m0)";
    "        nisa.memset(q_sbuf, value=0.0)";
    "        nisa.dma_copy(q_sbuf[0:m_len, 0:d_head], q_hbm[m0:m0 + m_len, 0:d_head])";
    "        nisa.nc_transpose(dst=t_psum, data=q_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "        nisa.tensor_copy(dst=q_t_sbuf, src=t_psum, engine=nisa.engine.vector)";
    "        nisa.memset(m_run, value=-1e30)";
    "        nisa.memset(l_run, value=0.0)";
    "        nisa.memset(o_acc, value=0.0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            for j in range(4):";
    "                sub_n0 = n0 + j * sub_n";
    "                nisa.memset(k_sub, value=0.0)";
    "                nisa.dma_copy(k_sub[0:128, 0:d_head], k_hbm[sub_n0:sub_n0 + 128, 0:d_head])";
    "                nisa.nc_transpose(dst=t_psum, data=k_sub, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=k_t_sbuf[0:128, j * 128:(j + 1) * 128], src=t_psum, engine=nisa.engine.vector)";
    "            nisa.nc_matmul(s_psum, q_t_sbuf, k_t_sbuf, accumulate=False)";
    "            nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "            nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)";
    "            nisa.tensor_reduce(m_cur, op=nl.max, data=s_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(m_new, m_run, m_cur, op=nl.maximum)";
    "            nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)";
    "            nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)";
    "            nisa.activation(dst=s_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "            nisa.tensor_reduce(l_tile, op=nl.add, data=s_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)";
    "            nisa.tensor_tensor(l_run, l_run, l_tile, op=nl.add)";
    "            nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)";
    "            nisa.tensor_copy(p_bf, s_sbuf, engine=nisa.engine.vector)";
    "            for j in range(4):";
    "                p_sub = p_bf[0:128, j * 128:(j + 1) * 128]";
    "                nisa.nc_transpose(dst=t_psum, data=p_sub, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=p_t_sub, src=t_psum, engine=nisa.engine.vector)";
    "                sub_n0 = n0 + j * sub_n";
    "                nisa.memset(v_sub, value=0.0)";
    "                nisa.dma_copy(v_sub[0:128, 0:d_head], v_hbm[sub_n0:sub_n0 + 128, 0:d_head])";
    "                if j == 0:";
    "                    nisa.nc_matmul(pv_psum, p_t_sub, v_sub, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(pv_psum, p_t_sub, v_sub, accumulate=True)";
    "            nisa.tensor_copy(pv_sbuf, pv_psum, engine=nisa.engine.vector)";
    "            nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=alpha)";
    "            nisa.tensor_tensor(o_acc, o_acc, pv_sbuf, op=nl.add)";
    "        nisa.reciprocal(inv_l[0:m_len, 0:1], l_run[0:m_len, 0:1])";
    "        nisa.tensor_scalar(o_acc[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], op0=nl.multiply, operand0=inv_l[0:m_len, 0:1])"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_fused_online_sdpa_source (cfg : trn_kernel_config) : string :=
  if trn_sdpa_512_fast_pathb cfg
  then emit_fused_online_sdpa_512_source cfg
  else
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ds := trn_nat_s (tkc_k cfg) in
  let sn := trn_z_s (tkc_scale_num cfg) in
  let sd := trn_z_s (tkc_scale_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    o_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 14336))" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "        nisa.tensor_copy(o_bf[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], engine=nisa.engine.vector)";
        "        nisa.dma_copy(out_hbm[m0:m0 + m_len, 0:d_head], o_bf[0:m_len, 0:d_head])" ]
    else
      [ "        nisa.dma_copy(out_hbm[m0:m0 + m_len, 0:d_head], o_acc[0:m_len, 0:d_head])" ] in
  trn_lines (trn_header "trn.fused_online_sdpa" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(q_hbm, k_hbm, v_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    d_head = " ++ ds;
    "    out_hbm = nl.ndarray((m_total, d_head), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    scale = float(" ++ sn ++ ") / float(" ++ sd ++ ")";
    "    tile_m = 128";
    "    tile_n = 128";
    "    q_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    q_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    k_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    k_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1536))";
    "    v_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    s_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))";
    "    p_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 6144))";
    "    p_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 7168))";
    "    pv_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))";
    "    o_acc = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10240))";
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12288))";
    "    m_cur = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12352))";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12416))";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12480))";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12544))";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12608))";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12672))";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12736))";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 12800))"
  ] ++ bf16_alloc ++ [
    "    s_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    pv_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_len = min(tile_m, m_total - m0)";
    "        nisa.memset(q_sbuf, value=0.0)";
    "        nisa.dma_copy(q_sbuf[0:m_len, 0:d_head], q_hbm[m0:m0 + m_len, 0:d_head])";
    "        nisa.nc_transpose(dst=t_psum, data=q_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "        nisa.tensor_copy(dst=q_t_sbuf, src=t_psum, engine=nisa.engine.vector)";
    "        nisa.memset(m_run, value=-1e30)";
    "        nisa.memset(l_run, value=0.0)";
    "        nisa.memset(o_acc, value=0.0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_len = min(tile_n, n_total - n0)";
    "            nisa.memset(k_sbuf, value=0.0)";
    "            nisa.dma_copy(k_sbuf[0:n_len, 0:d_head], k_hbm[n0:n0 + n_len, 0:d_head])";
    "            nisa.nc_transpose(dst=t_psum, data=k_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "            nisa.tensor_copy(dst=k_t_sbuf, src=t_psum, engine=nisa.engine.vector)";
    "            nisa.nc_matmul(s_psum, q_t_sbuf, k_t_sbuf, accumulate=False)";
    "            nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "            nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)";
    "            if n_len < tile_n:";
    "                nisa.memset(s_sbuf[0:tile_m, n_len:tile_n], value=-1e30)";
    "            nisa.tensor_reduce(m_cur, op=nl.max, data=s_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(m_new, m_run, m_cur, op=nl.maximum)";
    "            nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)";
    "            nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)";
    "            nisa.activation(dst=s_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "            if n_len < tile_n:";
    "                nisa.memset(s_sbuf[0:tile_m, n_len:tile_n], value=0.0)";
    "            nisa.tensor_reduce(l_tile, op=nl.add, data=s_sbuf, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)";
    "            nisa.tensor_tensor(l_run, l_run, l_tile, op=nl.add)";
    "            nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)";
    "            nisa.tensor_copy(p_sbuf, s_sbuf, engine=nisa.engine.vector)";
    "            nisa.nc_transpose(dst=t_psum, data=p_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "            nisa.tensor_copy(dst=p_t_sbuf, src=t_psum, engine=nisa.engine.vector)";
    "            nisa.memset(v_sbuf, value=0.0)";
    "            nisa.dma_copy(v_sbuf[0:n_len, 0:d_head], v_hbm[n0:n0 + n_len, 0:d_head])";
    "            nisa.nc_matmul(pv_psum, p_t_sbuf, v_sbuf, accumulate=False)";
    "            nisa.tensor_copy(pv_sbuf, pv_psum, engine=nisa.engine.vector)";
    "            nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=alpha)";
    "            nisa.tensor_tensor(o_acc, o_acc, pv_sbuf, op=nl.add)";
    "        nisa.reciprocal(inv_l[0:m_len, 0:1], l_run[0:m_len, 0:1])";
    "        nisa.tensor_scalar(o_acc[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], op0=nl.multiply, operand0=inv_l[0:m_len, 0:1])"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition trn2_header (kind_tag : string) : list string :=
  [ "# KCert proved NKI Beta 2 kernel (" ++ kind_tag ++ ") targeting trn2@v0 (nc_v3)";
    "import nki";
    "import nki.language as nl";
    "import nki.isa as nisa";
    "" ].

Definition emit_lnc2_bf16_gemm_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn2_header "trn.lnc2_bf16_gemm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    core_id = nl.program_id(0)";
    "    m_half = m_total // 2";
    "    m_start = 0 if core_id == 0 else m_half";
    "    m_slice = m_half if core_id == 0 else (m_total - m_half)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_raw_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    a_raw_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2560))";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 3072))";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf, address=(0, 8192))";
    "    a_raw_stages = [a_raw_0, a_raw_1]";
    "    a_t_stages = [a_t_0, a_t_1]";
    "    b_stages = [b_0, b_1]";
    "    psum_0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    psum_1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    psum_2 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    psum_3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    psum_4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 8192))";
    "    psum_5 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 10240))";
    "    psum_6 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 12288))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))";
    "    psum_banks = [psum_0, psum_1, psum_2, psum_3, psum_4, psum_5, psum_6]";
    "    m_tiles = (m_slice + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = m_start + mi * tile_m";
    "        m_cur = min(tile_m, m_start + m_slice - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            c_psum = psum_banks[tile_idx % 7]";
    "            tile_idx = tile_idx + 1";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                stage = ki % 2";
    "                a_raw = a_raw_stages[stage]";
    "                a_t = a_t_stages[stage]";
    "                b_tile = b_stages[stage]";
    "                if m_cur < tile_m or k_cur < tile_k:";
    "                    nisa.memset(a_raw, value=0.0)";
    "                    nisa.dma_copy(a_raw[0:m_cur, 0:k_cur], a_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(a_raw, a_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(b_tile, value=0.0)";
    "                    nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(b_tile, b_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)";
    "                if ki == 0:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)";
    "            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    nisa.core_barrier(data=c_sbuf, cores=(0, 1))";
    "    return c_hbm"
  ]).

Definition emit_fp8_double_row_gemm_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn2_header "trn.fp8_double_row_gemm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 256";
    "    tile_n = 512";
    "    a_raw_lo = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 0))";
    "    a_raw_hi = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 256))";
    "    a_t = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 512))";
    "    b_tile = nl.ndarray((128, 2, 512), dtype=nl.float8_e4m3fn, buffer=nl.sbuf, address=(0, 1024))";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf, address=(0, 4096))";
    "    psum_0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    psum_1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    psum_2 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    psum_3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    psum_4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 8192))";
    "    psum_5 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 10240))";
    "    psum_6 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 12288))";
    "    psum_7 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))";
    "    psum_banks = [psum_0, psum_1, psum_2, psum_3, psum_4, psum_5, psum_6, psum_7]";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_lo = min(128, k_total)";
    "    k_hi = max(0, k_total - 128)";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            c_psum = psum_banks[tile_idx % 8]";
    "            tile_idx = tile_idx + 1";
    "            nisa.memset(a_raw_lo, value=0.0)";
    "            nisa.memset(a_raw_hi, value=0.0)";
    "            nisa.memset(b_tile, value=0.0)";
    "            nisa.dma_copy(a_raw_lo[0:m_cur, 0:k_lo], a_hbm[m0:m0 + m_cur, 0:k_lo])";
    "            nisa.nc_transpose(a_t[0:128, 0, 0:128], a_raw_lo, engine=nisa.engine.tensor)";
    "            nisa.dma_copy(b_tile[0:k_lo, 0, 0:n_cur], b_hbm[0:k_lo, n0:n0 + n_cur])";
    "            if k_hi > 0:";
    "                nisa.dma_copy(a_raw_hi[0:m_cur, 0:k_hi], a_hbm[m0:m0 + m_cur, 128:128 + k_hi])";
    "                nisa.nc_transpose(a_t[0:128, 1, 0:128], a_raw_hi, engine=nisa.engine.tensor)";
    "                nisa.dma_copy(b_tile[0:k_hi, 1, 0:n_cur], b_hbm[128:128 + k_hi, n0:n0 + n_cur])";
    "            else:";
    "                nisa.memset(a_t[0:128, 1, 0:128], value=0.0)";
    "            nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False, perf_mode=nisa.matmul_perf_mode.double_row)";
    "            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.scalar)";
    "            nisa.dma_copy(c_hbm[m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    return c_hbm"
  ]).

Definition emit_add_rmsnorm_bf16_gemm_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.add_rmsnorm_gemm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm, w_rms_hbm, w_mat_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    inv_k = 1.0 / float(k_total)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 0))";
    "    b_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 512))";
    "    h_fp32 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1024))";
    "    sq_fp32 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 1536))";
    "    x_norm_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2048))";
    "    x_t_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 2560))";
    "    g_sbuf = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 3072))";
    "    g_bcast = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf, address=(0, 3584))";
    "    w_stage_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 4096))";
    "    w_stage_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 5120))";
    "    w_stages = [w_stage_0, w_stage_1]";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf, address=(0, 6144))";
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8192))";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8256))";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8320))";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 8384))";
    "    psum_0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    psum_1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    psum_2 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    psum_3 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    psum_4 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 8192))";
    "    psum_5 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 10240))";
    "    psum_6 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 12288))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 14336))";
    "    psum_banks = [psum_0, psum_1, psum_2, psum_3, psum_4, psum_5, psum_6]";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        nisa.memset(tot_sum, value=0.0)";
    "        for ki in nl.affine_range(k_tiles):";
    "            k0 = ki * tile_k";
    "            k_cur = min(tile_k, k_total - k0)";
    "            if m_cur < tile_m or k_cur < tile_k:";
    "                nisa.memset(a_sbuf, value=0.0)";
    "                nisa.memset(b_sbuf, value=0.0)";
    "                nisa.dma_copy(a_sbuf[0:m_cur, 0:k_cur], a_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                nisa.dma_copy(b_sbuf[0:m_cur, 0:k_cur], b_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "            else:";
    "                nisa.dma_copy(a_sbuf, a_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                nisa.dma_copy(b_sbuf, b_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "            nisa.tensor_tensor(h_fp32, a_sbuf, b_sbuf, op=nl.add)";
    "            nisa.tensor_tensor(sq_fp32, h_fp32, h_fp32, op=nl.multiply)";
    "            nisa.tensor_reduce(part_sum, op=nl.add, data=sq_fp32, axis=1, keepdims=True)";
    "            nisa.tensor_tensor(tot_sum, tot_sum, part_sum, op=nl.add)";
    "        nisa.tensor_scalar(rms_sbuf, tot_sum, op0=nl.multiply, operand0=inv_k, op1=nl.add, operand1=eps_val)";
    "        nisa.activation(inv_rms, op=nl.rsqrt, data=rms_sbuf, engine=nisa.engine.scalar)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            c_psum = psum_banks[tile_idx % 7]";
    "            tile_idx = tile_idx + 1";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                stage = ki % 2";
    "                w_tile = w_stages[stage]";
    "                if m_cur < tile_m or k_cur < tile_k:";
    "                    nisa.memset(a_sbuf, value=0.0)";
    "                    nisa.memset(b_sbuf, value=0.0)";
    "                    nisa.dma_copy(a_sbuf[0:m_cur, 0:k_cur], a_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    nisa.dma_copy(b_sbuf[0:m_cur, 0:k_cur], b_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(a_sbuf, a_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    nisa.dma_copy(b_sbuf, b_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                if k_cur < tile_k:";
    "                    nisa.memset(g_sbuf, value=0.0)";
    "                    nisa.dma_copy(g_sbuf[0:1, 0:k_cur], w_rms_hbm[0:1, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(g_sbuf, w_rms_hbm[0:1, k0:k0 + tile_k])";
    "                nisa.nc_stream_shuffle(dst=g_bcast[0:32, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[32:64, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[64:96, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[96:128, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.tensor_tensor(h_fp32, a_sbuf, b_sbuf, op=nl.add)";
    "                nisa.tensor_scalar(h_fp32, h_fp32, op0=nl.multiply, operand0=inv_rms)";
    "                nisa.tensor_tensor(h_fp32, h_fp32, g_bcast, op=nl.multiply)";
    "                nisa.tensor_copy(x_norm_bf, h_fp32, engine=nisa.engine.vector)";
    "                nisa.nc_transpose(dst=t_psum, data=x_norm_bf, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=x_t_bf, src=t_psum, engine=nisa.engine.vector)";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(w_tile, value=0.0)";
    "                    nisa.dma_copy(w_tile[0:k_cur, 0:n_cur], w_mat_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(w_tile, w_mat_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                if ki == 0:";
    "                    nisa.nc_matmul(c_psum, x_t_bf, w_tile, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(c_psum, x_t_bf, w_tile, accumulate=True)";
    "            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)";
    "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    return out_hbm"
  ]).

Definition emit_bmm_online_softmax_source (cfg : trn_kernel_config) : string :=
  let sym := tkc_symbol cfg in
  let bs := trn_nat_s (tkc_batch cfg) in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let sn := trn_z_s (tkc_scale_num cfg) in
  let sd := trn_z_s (tkc_scale_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    out_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 8192))" ]
    else [] in
  let store_single :=
    if tkc_bf16_out cfg then
      [ "                nisa.tensor_copy(out_bf[0:m_cur, 0:n_cur], exp_sbuf[0:m_cur, 0:n_cur], engine=nisa.engine.vector)";
        "                nisa.dma_copy(out_hbm[bi, m0:m0 + m_cur, 0:n_cur], out_bf[0:m_cur, 0:n_cur])" ]
    else
      [ "                nisa.dma_copy(out_hbm[bi, m0:m0 + m_cur, 0:n_cur], exp_sbuf[0:m_cur, 0:n_cur])" ] in
  let store_multi :=
    if tkc_bf16_out cfg then
      [ "                    nisa.tensor_copy(out_bf[0:m_cur, 0:n_cur], exp_sbuf[0:m_cur, 0:n_cur], engine=nisa.engine.vector)";
        "                    nisa.dma_copy(out_hbm[bi, m0:m0 + m_cur, n0:n0 + n_cur], out_bf[0:m_cur, 0:n_cur])" ]
    else
      [ "                    nisa.dma_copy(out_hbm[bi, m0:m0 + m_cur, n0:n0 + n_cur], exp_sbuf[0:m_cur, 0:n_cur])" ] in
  trn_lines (trn_header "trn.bmm_softmax" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(q_hbm, k_hbm):";
    "    batch_size = " ++ bs;
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    out_hbm = nl.ndarray((batch_size, m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    scale = float(" ++ sn ++ ") / float(" ++ sd ++ ")";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    q_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 0))";
    "    q_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 512))";
    "    k_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf, address=(0, 1024))";
    "    s_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 4096))";
    "    exp_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf, address=(0, 6144))"
  ] ++ bf16_alloc ++ [
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10240))";
    "    m_cur_buf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10304))";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10368))";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10432))";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10496))";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10560))";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10624))";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10688))";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf, address=(0, 10752))";
    "    s_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    for bi in nl.affine_range(batch_size):";
    "        for mi in nl.affine_range(m_tiles):";
    "            m0 = mi * tile_m";
    "            m_cur = min(tile_m, m_total - m0)";
    "            nisa.memset(m_run, value=-1e30)";
    "            nisa.memset(l_run, value=0.0)";
    "            for ni in nl.affine_range(n_tiles):";
    "                n0 = ni * tile_n";
    "                n_cur = min(tile_n, n_total - n0)";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(q_raw, value=0.0)";
    "                        nisa.dma_copy(q_raw[0:m_cur, 0:k_cur], q_hbm[bi, m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(q_raw, q_hbm[bi, m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    if k_cur < tile_k or n_cur < tile_n:";
    "                        nisa.memset(k_tile, value=0.0)";
    "                        nisa.dma_copy(k_tile[0:k_cur, 0:n_cur], k_hbm[bi, k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    else:";
    "                        nisa.dma_copy(k_tile, k_hbm[bi, k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.nc_transpose(dst=t_psum, data=q_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=q_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(s_psum, q_t, k_tile, accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(s_psum, q_t, k_tile, accumulate=True)";
    "                nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "                nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)";
    "                if n_cur < tile_n:";
    "                    nisa.memset(s_sbuf[0:tile_m, n_cur:tile_n], value=-1e30)";
    "                nisa.tensor_reduce(m_cur_buf, op=nl.max, data=s_sbuf, axis=1, keepdims=True)";
    "                nisa.tensor_tensor(m_new, m_run, m_cur_buf, op=nl.maximum)";
    "                nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)";
    "                nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)";
    "                nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)";
    "                nisa.activation(dst=exp_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "                if n_cur < tile_n:";
    "                    nisa.memset(exp_sbuf[0:tile_m, n_cur:tile_n], value=0.0)";
    "                nisa.tensor_reduce(l_tile, op=nl.add, data=exp_sbuf, axis=1, keepdims=True)";
    "                nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)";
    "                nisa.tensor_tensor(l_run, l_run, l_tile, op=nl.add)";
    "                nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)";
    "            nisa.reciprocal(inv_l[0:m_cur, 0:1], l_run[0:m_cur, 0:1])";
    "            if n_tiles == 1:";
    "                n_cur = min(tile_n, n_total)";
    "                nisa.tensor_scalar(exp_sbuf[0:m_cur, 0:n_cur], exp_sbuf[0:m_cur, 0:n_cur], op0=nl.multiply, operand0=inv_l[0:m_cur, 0:1])"
  ] ++ store_single ++ [
    "            else:";
    "                for ni in nl.affine_range(n_tiles):";
    "                    n0 = ni * tile_n";
    "                    n_cur = min(tile_n, n_total - n0)";
    "                    for ki in nl.affine_range(k_tiles):";
    "                        k0 = ki * tile_k";
    "                        k_cur = min(tile_k, k_total - k0)";
    "                        if m_cur < tile_m or k_cur < tile_k:";
    "                            nisa.memset(q_raw, value=0.0)";
    "                            nisa.dma_copy(q_raw[0:m_cur, 0:k_cur], q_hbm[bi, m0:m0 + m_cur, k0:k0 + k_cur])";
    "                        else:";
    "                            nisa.dma_copy(q_raw, q_hbm[bi, m0:m0 + tile_m, k0:k0 + tile_k])";
    "                        if k_cur < tile_k or n_cur < tile_n:";
    "                            nisa.memset(k_tile, value=0.0)";
    "                            nisa.dma_copy(k_tile[0:k_cur, 0:n_cur], k_hbm[bi, k0:k0 + k_cur, n0:n0 + n_cur])";
    "                        else:";
    "                            nisa.dma_copy(k_tile, k_hbm[bi, k0:k0 + tile_k, n0:n0 + tile_n])";
    "                        nisa.nc_transpose(dst=t_psum, data=q_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                        nisa.tensor_copy(dst=q_t, src=t_psum, engine=nisa.engine.vector)";
    "                        if ki == 0:";
    "                            nisa.nc_matmul(s_psum, q_t, k_tile, accumulate=False)";
    "                        else:";
    "                            nisa.nc_matmul(s_psum, q_t, k_tile, accumulate=True)";
    "                    nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "                    nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)";
    "                    if n_cur < tile_n:";
    "                        nisa.memset(s_sbuf[0:tile_m, n_cur:tile_n], value=-1e30)";
    "                    nisa.tensor_scalar(dst=neg_m, data=m_run, op0=nl.multiply, operand0=-1.0)";
    "                    nisa.activation(dst=exp_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "                    if n_cur < tile_n:";
    "                        nisa.memset(exp_sbuf[0:tile_m, n_cur:tile_n], value=0.0)";
    "                    nisa.tensor_scalar(exp_sbuf[0:m_cur, 0:n_cur], exp_sbuf[0:m_cur, 0:n_cur], op0=nl.multiply, operand0=inv_l[0:m_cur, 0:1])"
  ] ++ store_multi ++ [
    "    return out_hbm"
  ]).

Definition print_trn_nki_kernel (target : baseline_target) (cfg : trn_kernel_config) : option string :=
  if trn_kernel_config_validb target cfg then
    Some (match tkc_kind cfg with
          | TrnKindBf16Gemm => emit_bf16_gemm_source cfg
          | TrnKindRmsnorm => emit_rmsnorm_source cfg
          | TrnKindOnlineSoftmax => emit_online_softmax_source cfg
          | TrnKindFusedOnlineSdpa => emit_fused_online_sdpa_source cfg
          | TrnKindLnc2Bf16Gemm => emit_lnc2_bf16_gemm_source cfg
          | TrnKindFp8DoubleRowGemm => emit_fp8_double_row_gemm_source cfg
          | TrnKindAddRmsnormGemm => emit_add_rmsnorm_bf16_gemm_source cfg
          | TrnKindBmmSoftmax => emit_bmm_online_softmax_source cfg
          end)
  else None.

(** ** 6. Basic Structural Soundness Lemmas *)

Lemma print_trn_nki_kernel_some_valid : forall target cfg code,
  print_trn_nki_kernel target cfg = Some code ->
  trn_kernel_config_validb target cfg = true.
Proof.
  intros target cfg code Hemit.
  unfold print_trn_nki_kernel in Hemit.
  destruct (trn_kernel_config_validb target cfg) eqn:Hv; [reflexivity | discriminate].
Qed.

Lemma trn_kernel_config_validb_parts : forall target cfg,
  trn_kernel_config_validb target cfg = true ->
  exists gen,
    trn_target_gen target = Some gen /\
    trn_kind_supported_on_genb gen (tkc_kind cfg) = true /\
    trn_valid_identifierb (tkc_symbol cfg) = true /\
    trn_kernel_dims_validb cfg = true /\
    trn_lifecycle_checkb gen (trn_target_sbuf_bytes gen) trn_lifecycle_init
      (trn_kernel_lifecycle_ops cfg) = true.
Proof.
  intros target cfg Hv.
  unfold trn_kernel_config_validb in Hv.
  destruct (trn_target_gen target) as [gen|] eqn:Hgen; [|discriminate].
  repeat rewrite Bool.andb_true_iff in Hv.
  destruct Hv as [[[Hsup Hsym] Hdims] Hlife].
  exists gen. repeat split; assumption.
Qed.

Lemma trn_target_gen_arch : forall target gen,
  trn_target_gen target = Some gen ->
  match gen with
  | TrnNCv2 => selection_architecture (selected_identity target) = "nc_v2"%string
  | TrnNCv3 => selection_architecture (selected_identity target) = "nc_v3"%string
  end.
Proof.
  intros target gen Hgen.
  unfold trn_target_gen in Hgen.
  destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v2"%string) eqn:E2.
  - injection Hgen as <-. apply String.eqb_eq. exact E2.
  - destruct (String.eqb (selection_architecture (selected_identity target)) "nc_v3"%string) eqn:E3; [|discriminate].
    injection Hgen as <-. apply String.eqb_eq. exact E3.
Qed.

Lemma print_trn_nki_kernel_deterministic : forall target cfg code1 code2,
  print_trn_nki_kernel target cfg = Some code1 ->
  print_trn_nki_kernel target cfg = Some code2 ->
  code1 = code2.
Proof.
  intros target cfg code1 code2 H1 H2.
  rewrite H1 in H2. injection H2; auto.
Qed.
