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
From Kcert.Analyses.trainium Require Import TrnLifecycleTheory TrnLayoutAndPaddingTheory
  Trn2ExtensionsTheory TrnPerfLifecycleTheory TrnNkibenchComputeTheory TrnNkibenchSeqTheory
  TrnRooflineV2Theory.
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
| TrnKindBmmSoftmax
| TrnKindTransposeMatmul
| TrnKindBmm
| TrnKindRmsnormMatmul
| TrnKindMatmulAddRmsnorm
| TrnKindSwiGlu
| TrnKindLora
| TrnKindGqaCausalSdpa
| TrnKindSilu
| TrnKindRope
| TrnKindAdamW
| TrnKindMambaScan.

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
  tkc_batch : nat;
  tkc_lhs_transposed : bool;
  tkc_has_residual_add : bool;
  tkc_rank : nat;
  tkc_n_q_heads : nat;
  tkc_n_kv_heads : nat;
  tkc_kv_w : nat;
  tkc_causal : bool;
  tkc_sbuf_ssa_unpin : bool;
  tkc_roofline_v2 : bool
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
  else if String.eqb s "trn.transpose_matmul" then Some TrnKindTransposeMatmul
  else if String.eqb s "trn.bmm" then Some TrnKindBmm
  else if String.eqb s "trn.rmsnorm_matmul" then Some TrnKindRmsnormMatmul
  else if String.eqb s "trn.matmul_add_rmsnorm" then Some TrnKindMatmulAddRmsnorm
  else if String.eqb s "trn.swiglu" then Some TrnKindSwiGlu
  else if String.eqb s "trn.lora" then Some TrnKindLora
  else if String.eqb s "trn.gqa_causal_sdpa" then Some TrnKindGqaCausalSdpa
  else if String.eqb s "trn.silu" then Some TrnKindSilu
  else if String.eqb s "trn.rope" then Some TrnKindRope
  else if String.eqb s "trn.adamw" then Some TrnKindAdamW
  else if String.eqb s "trn.mamba_scan" then Some TrnKindMambaScan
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
  | TrnKindTransposeMatmul => "trn.transpose_matmul"
  | TrnKindBmm => "trn.bmm"
  | TrnKindRmsnormMatmul => "trn.rmsnorm_matmul"
  | TrnKindMatmulAddRmsnorm => "trn.matmul_add_rmsnorm"
  | TrnKindSwiGlu => "trn.swiglu"
  | TrnKindLora => "trn.lora"
  | TrnKindGqaCausalSdpa => "trn.gqa_causal_sdpa"
  | TrnKindSilu => "trn.silu"
  | TrnKindRope => "trn.rope"
  | TrnKindAdamW => "trn.adamw"
  | TrnKindMambaScan => "trn.mamba_scan"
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

Definition trn_gqa_kv_w_validb (kv_w : nat) : bool :=
  Nat.eqb kv_w 512 || Nat.eqb kv_w 1024 || Nat.eqb kv_w 2048.

Definition trn_kernel_lifecycle_ops (cfg : trn_kernel_config) : list trn_lifecycle_op :=
  match tkc_kind cfg with
  | TrnKindBf16Gemm =>
      if tkc_lhs_transposed cfg then trn_gemm_8bank_pretransposed_ops
      else if trn_gemm_2x2_fast_pathb cfg then trn_gemm_2x2_pingpong_ops
      else trn_bf16_gemm_lifecycle_ops
  | TrnKindRmsnorm => trn_rmsnorm_lifecycle_ops
  | TrnKindOnlineSoftmax => trn_online_softmax_lifecycle_ops
  | TrnKindFusedOnlineSdpa =>
      if trn_sdpa_512_fast_pathb cfg then trn_sdpa_512_tile_ops
      else trn_fused_online_sdpa_lifecycle_ops
  | TrnKindLnc2Bf16Gemm => trn_bf16_gemm_lifecycle_ops
  | TrnKindFp8DoubleRowGemm => trn_fp8_double_row_gemm_lifecycle_ops
  | TrnKindAddRmsnormGemm => trn_add_rmsnorm_gemm_lifecycle_ops
  | TrnKindBmmSoftmax =>
      if tkc_roofline_v2 cfg then trn_dual_engine_psum_drain_ops
      else trn_bmm_softmax_lifecycle_ops
  | TrnKindTransposeMatmul => trn_gemm_8bank_pretransposed_ops
  | TrnKindBmm => trn_bf16_gemm_lifecycle_ops
  | TrnKindRmsnormMatmul => trn_add_rmsnorm_gemm_lifecycle_ops
  | TrnKindMatmulAddRmsnorm => trn_matmul_add_rmsnorm_ops
  | TrnKindSwiGlu =>
      if tkc_roofline_v2 cfg then trn_swiglu_all_weights_sbuf_ops
      else trn_swiglu_dual_proj_ops
  | TrnKindLora => trn_lora_fused_ops
  | TrnKindGqaCausalSdpa =>
      if Nat.eqb (tkc_kv_w cfg) 512 then trn_gqa_wide_kv_ops_for 512
      else if Nat.eqb (tkc_kv_w cfg) 1024 then trn_gqa_wide_kv_ops_for 1024
      else trn_gqa_wide_kv_ops_for 2048
  | TrnKindSilu => trn_silu_streaming_ops
  | TrnKindRope =>
      if tkc_roofline_v2 cfg then trn_rope_pack128_ops
      else trn_rope_streaming_ops
  | TrnKindAdamW =>
      if tkc_roofline_v2 cfg then trn_adamw_se_offload_ops
      else trn_adamw_inplace_ops
  | TrnKindMambaScan =>
      if tkc_roofline_v2 cfg then trn_mamba_fused_exp_ops
      else trn_mamba_scan_ops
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
  | TrnKindAddRmsnormGemm | TrnKindBmmSoftmax
  | TrnKindTransposeMatmul | TrnKindBmm | TrnKindRmsnormMatmul
  | TrnKindMatmulAddRmsnorm | TrnKindSwiGlu | TrnKindLora
  | TrnKindGqaCausalSdpa | TrnKindSilu | TrnKindRope | TrnKindAdamW | TrnKindMambaScan => true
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
  intros gen [kind sym m n k en ed sn sd bf16 b lt hr rk nqh nkvh kvw cs unpin rv2] Hsup.
  destruct gen, kind; cbn in Hsup; try discriminate;
    unfold trn_kernel_lifecycle_ops; cbn [tkc_kind tkc_lhs_transposed tkc_kv_w tkc_roofline_v2].
  - destruct lt; [exact trn_gemm_8bank_pretransposed_ok | destruct (trn_gemm_2x2_fast_pathb _); vm_compute; reflexivity].
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct (trn_sdpa_512_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct rv2; [exact trn_dual_engine_psum_drain_lifecycle_ok | vm_compute; reflexivity].
  - exact trn_gemm_8bank_pretransposed_ok.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - exact trn_matmul_add_rmsnorm_lifecycle_ok.
  - destruct rv2; [exact trn_swiglu_all_weights_sbuf_lifecycle_ok | exact trn_swiglu_dual_proj_lifecycle_ok].
  - exact trn_lora_fused_lifecycle_ok.
  - destruct (Nat.eqb kvw 512); [vm_compute; reflexivity | destruct (Nat.eqb kvw 1024); vm_compute; reflexivity].
  - exact trn_silu_streaming_ok.
  - destruct rv2; [exact trn_rope_pack128_lifecycle_ok | exact trn_rope_streaming_ok].
  - destruct rv2; [exact trn_adamw_se_offload_lifecycle_ok | exact trn_adamw_inplace_ok].
  - destruct rv2; [exact trn_mamba_fused_exp_lifecycle_ok | exact trn_mamba_scan_lifecycle_ok].
  - destruct lt; [exact trn_gemm_8bank_pretransposed_valid_on_trn2 | destruct (trn_gemm_2x2_fast_pathb _); vm_compute; reflexivity].
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct (trn_sdpa_512_fast_pathb _); vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - destruct rv2; [exact trn_dual_engine_psum_drain_lifecycle_valid_on_trn2 | vm_compute; reflexivity].
  - exact trn_gemm_8bank_pretransposed_valid_on_trn2.
  - vm_compute; reflexivity.
  - vm_compute; reflexivity.
  - exact trn_matmul_add_rmsnorm_valid_on_trn2.
  - destruct rv2; [exact trn_swiglu_all_weights_sbuf_lifecycle_valid_on_trn2 | exact trn_swiglu_dual_proj_valid_on_trn2].
  - exact trn_lora_fused_valid_on_trn2.
  - destruct (Nat.eqb kvw 512); [vm_compute; reflexivity | destruct (Nat.eqb kvw 1024); vm_compute; reflexivity].
  - exact trn_silu_streaming_valid_on_trn2.
  - destruct rv2; [exact trn_rope_pack128_lifecycle_valid_on_trn2 | exact trn_rope_streaming_valid_on_trn2].
  - destruct rv2; [exact trn_adamw_se_offload_lifecycle_valid_on_trn2 | exact trn_adamw_inplace_valid_on_trn2].
  - destruct rv2; [exact trn_mamba_fused_exp_lifecycle_valid_on_trn2 | exact trn_mamba_scan_lifecycle_valid_on_trn2].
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
  | TrnKindTransposeMatmul =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg)
  | TrnKindBmm =>
      Nat.ltb 0 (tkc_batch cfg) && Nat.ltb 0 (tkc_m cfg) &&
      Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg)
  | TrnKindRmsnormMatmul =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) &&
      (0 <? tkc_eps_num cfg) && (0 <? tkc_eps_den cfg)
  | TrnKindMatmulAddRmsnorm =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) &&
      (0 <? tkc_eps_num cfg) && (0 <? tkc_eps_den cfg)
  | TrnKindSwiGlu =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) &&
      (if tkc_roofline_v2 cfg then Nat.leb (tkc_k cfg) 6144 else true)
  | TrnKindLora =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      Nat.ltb 0 (tkc_k cfg) && Nat.ltb 0 (tkc_rank cfg)
  | TrnKindGqaCausalSdpa =>
      Nat.ltb 0 (tkc_batch cfg) && Nat.ltb 0 (tkc_m cfg) &&
      Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg) && Nat.leb (tkc_k cfg) 128 &&
      Nat.ltb 0 (tkc_n_kv_heads cfg) && Nat.ltb 0 (tkc_n_q_heads cfg) &&
      Nat.eqb (tkc_n_q_heads cfg mod tkc_n_kv_heads cfg) 0 &&
      trn_gqa_kv_w_validb (tkc_kv_w cfg) &&
      (0 <? tkc_scale_num cfg) && (0 <? tkc_scale_den cfg)
  | TrnKindSilu =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg)
  | TrnKindRope =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      Nat.eqb (tkc_n cfg mod 2) 0
  | TrnKindAdamW =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) &&
      (0 <? tkc_eps_num cfg) && (0 <? tkc_eps_den cfg)
  | TrnKindMambaScan =>
      Nat.ltb 0 (tkc_m cfg) && Nat.ltb 0 (tkc_n cfg) && Nat.ltb 0 (tkc_k cfg)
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

Definition trn_sbuf_addr_suffix (unpin : bool) (byte_off : nat) : string :=
  if unpin then ""
  else ", address=(0, " ++ trn_nat_s byte_off ++ ")".

Definition trn_sbuf_addr_suffix_z (unpin : bool) (byte_off : Z) : string :=
  if unpin then ""
  else ", address=(0, " ++ trn_z_s byte_off ++ ")".

Lemma trn_sbuf_addr_suffix_z_eq : forall unpin n,
  trn_sbuf_addr_suffix unpin n = trn_sbuf_addr_suffix_z unpin (Z.of_nat n).
Proof.
  intros unpin n. reflexivity.
Qed.

Definition emit_bf16_gemm_2x2_blocked_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
    "    a_raw_00 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_raw_01 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 256%Z ++ ")";
    "    a_t_00 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    a_t_01 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 768%Z ++ ")";
    "    b_00 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    b_01 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_raw_10 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    a_raw_11 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3328%Z ++ ")";
    "    a_t_10 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3584%Z ++ ")";
    "    a_t_11 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3840%Z ++ ")";
    "    b_10 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    b_11 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 5120%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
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

Definition emit_transpose_matmul_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.transpose_matmul (8-bank pre-transposed, 0 transpose banks)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_t_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    a_t_stages = [a_t_0, a_t_1]";
    "    b_stages = [b_0, b_1]";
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
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            c_psum = psum_banks[tile_idx % 8]";
    "            tile_idx = tile_idx + 1";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                stage = ki % 2";
    "                a_t = a_t_stages[stage]";
    "                b_tile = b_stages[stage]";
    "                if k_cur < tile_k or m_cur < tile_m:";
    "                    nisa.memset(a_t, value=0.0)";
    "                    nisa.dma_copy(a_t[0:k_cur, 0:m_cur], a_t_hbm[k0:k0 + k_cur, m0:m0 + m_cur])";
    "                else:";
    "                    nisa.dma_copy(a_t, a_t_hbm[k0:k0 + tile_k, m0:m0 + tile_m])";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(b_tile, value=0.0)";
    "                    nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(b_tile, b_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                if ki == 0:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)";
    "            nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)";
    "            nisa.dma_copy(c_hbm[m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    return c_hbm"
  ]).

Definition emit_bf16_gemm_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  if tkc_lhs_transposed cfg
  then emit_transpose_matmul_source cfg
  else if trn_gemm_2x2_fast_pathb cfg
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
    "    a_raw_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    a_raw_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y_bf16 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")" ]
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
    "    x_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    sq_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4160%Z ++ ")";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4224%Z ++ ")";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4288%Z ++ ")";
    "    g_sbuf = nl.ndarray((1, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    y_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    g_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")"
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    out_bf16 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")" ]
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
    "    x_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    exp_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    m_cur_buf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4160%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4224%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4288%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4352%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4416%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4480%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4544%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4608%Z ++ ")"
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ds := trn_nat_s (tkc_k cfg) in
  let sn := trn_z_s (tkc_scale_num cfg) in
  let sd := trn_z_s (tkc_scale_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    o_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 16384%Z ++ ")" ]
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
    "    q_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    q_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    k_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    k_t_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    v_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    s_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    p_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    p_t_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    pv_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
    "    o_acc = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18432%Z ++ ")";
    "    m_cur = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18496%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18560%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18624%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18688%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18752%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18816%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18880%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18944%Z ++ ")";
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
      [ "    o_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")" ]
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
    "    q_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    q_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    k_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    k_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1536%Z ++ ")";
    "    v_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    s_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    p_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    p_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 7168%Z ++ ")";
    "    pv_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    o_acc = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
    "    m_cur = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12352%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12416%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12480%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12544%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12608%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12672%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12736%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12800%Z ++ ")"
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
    "    a_raw_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    a_raw_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
    "    a_raw_lo = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_raw_hi = nl.ndarray((128, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf" ++ sbuf_addr 256%Z ++ ")";
    "    a_t = nl.ndarray((128, 2, 128), dtype=nl.float8_e4m3fn, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    b_tile = nl.ndarray((128, 2, 512), dtype=nl.float8_e4m3fn, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
    "    a_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    b_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    h_fp32 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    sq_fp32 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 1536%Z ++ ")";
    "    x_norm_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    x_t_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    g_sbuf = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    g_bcast = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3584%Z ++ ")";
    "    w_stage_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    w_stage_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 5120%Z ++ ")";
    "    w_stages = [w_stage_0, w_stage_1]";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8256%Z ++ ")";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8320%Z ++ ")";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8384%Z ++ ")";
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
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
      [ "    out_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")" ]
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
    "    q_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    q_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    k_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    s_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    exp_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    m_cur_buf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10304%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10368%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10432%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10496%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10560%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10624%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10688%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10752%Z ++ ")";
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

Definition emit_bmm_online_softmax_v2_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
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
      [ "    out_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")" ]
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
  trn_lines (trn_header "trn.bmm_softmax (Roofline V2 Pass V2-1: 50/50 dual-engine VE+SE PSUM drain)" ++ [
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
    "    q_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    q_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    k_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    s_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    exp_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    m_cur_buf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10304%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10368%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10432%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10496%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10560%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10624%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10688%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10752%Z ++ ")";
    "    s_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    split = n_tiles // 2";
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
    "                if ni < split:";
    "                    nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "                else:";
    "                    nisa.activation(s_sbuf, op=nl.copy, data=s_psum, scale=1.0, engine=nisa.engine.scalar)";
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
    "                    if ni < split:";
    "                        nisa.tensor_copy(s_sbuf, s_psum, engine=nisa.engine.vector)";
    "                    else:";
    "                        nisa.activation(s_sbuf, op=nl.copy, data=s_psum, scale=1.0, engine=nisa.engine.scalar)";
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

Definition emit_bmm_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let bs := trn_nat_s (tkc_batch cfg) in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.bmm" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm):";
    "    batch_size = " ++ bs;
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    c_hbm = nl.ndarray((batch_size, m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_raw_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_t_0 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    b_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    a_raw_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_t_1 = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    b_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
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
    "    for bi in nl.affine_range(batch_size):";
    "        for mi in nl.affine_range(m_tiles):";
    "            m0 = mi * tile_m";
    "            m_cur = min(tile_m, m_total - m0)";
    "            for ni in nl.affine_range(n_tiles):";
    "                n0 = ni * tile_n";
    "                n_cur = min(tile_n, n_total - n0)";
    "                c_psum = psum_banks[tile_idx % 7]";
    "                tile_idx = tile_idx + 1";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    stage = ki % 2";
    "                    a_raw = a_raw_stages[stage]";
    "                    a_t = a_t_stages[stage]";
    "                    b_tile = b_stages[stage]";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(a_raw, value=0.0)";
    "                        nisa.dma_copy(a_raw[0:m_cur, 0:k_cur], a_hbm[bi, m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(a_raw, a_hbm[bi, m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    if k_cur < tile_k or n_cur < tile_n:";
    "                        nisa.memset(b_tile, value=0.0)";
    "                        nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[bi, k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    else:";
    "                        nisa.dma_copy(b_tile, b_hbm[bi, k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)";
    "                nisa.tensor_copy(c_sbuf, c_psum, engine=nisa.engine.vector)";
    "                nisa.dma_copy(c_hbm[bi, m0:m0 + m_cur, n0:n0 + n_cur], c_sbuf[0:m_cur, 0:n_cur])";
    "    return c_hbm"
  ]).

Definition emit_rmsnorm_matmul_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.rmsnorm_matmul" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, w_rms_hbm, w_mat_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    inv_k = 1.0 / float(k_total)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    x_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    sq_fp32 = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    x_norm_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    x_t_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    g_sbuf = nl.ndarray((1, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    g_bcast = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3584%Z ++ ")";
    "    w_stage_0 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    w_stage_1 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 5120%Z ++ ")";
    "    w_stages = [w_stage_0, w_stage_1]";
    "    c_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8256%Z ++ ")";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8320%Z ++ ")";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8384%Z ++ ")";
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
    "                nisa.memset(x_sbuf, value=0.0)";
    "                nisa.dma_copy(x_sbuf[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "            else:";
    "                nisa.dma_copy(x_sbuf, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "            nisa.tensor_tensor(sq_fp32, x_sbuf, x_sbuf, op=nl.multiply)";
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
    "                    nisa.memset(x_sbuf, value=0.0)";
    "                    nisa.dma_copy(x_sbuf[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(x_sbuf, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                if k_cur < tile_k:";
    "                    nisa.memset(g_sbuf, value=0.0)";
    "                    nisa.dma_copy(g_sbuf[0:1, 0:k_cur], w_rms_hbm[0:1, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(g_sbuf, w_rms_hbm[0:1, k0:k0 + tile_k])";
    "                nisa.nc_stream_shuffle(dst=g_bcast[0:32, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[32:64, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[64:96, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=g_bcast[96:128, 0:128], src=g_sbuf, shuffle_mask=[0] * 32)";
    "                nisa.tensor_scalar(x_sbuf, x_sbuf, op0=nl.multiply, operand0=inv_rms)";
    "                nisa.tensor_tensor(x_sbuf, x_sbuf, g_bcast, op=nl.multiply)";
    "                nisa.tensor_copy(x_norm_bf, x_sbuf, engine=nisa.engine.vector)";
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

Definition emit_matmul_add_rmsnorm_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y_bf16 = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 18432%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(y_bf16[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_bf16[0:m_cur, 0:n_cur])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_sbuf[0:m_cur, 0:n_cur])" ] in
  trn_lines (trn_header "trn.matmul_add_rmsnorm (Pass 2 fused epilogue)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(a_hbm, b_hbm, c_hbm, w_rms_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    inv_n = 1.0 / float(n_total)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    a_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    a_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    b_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    ab_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    c_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    h_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    sq_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    g_sbuf = nl.ndarray((1, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
    "    g_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")";
    "    y_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 16384%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    part_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 20480%Z ++ ")";
    "    tot_sum = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 20544%Z ++ ")";
    "    rms_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 20608%Z ++ ")";
    "    inv_rms = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 20672%Z ++ ")";
    "    c_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        nisa.memset(tot_sum, value=0.0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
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
    "            nisa.tensor_copy(ab_sbuf, c_psum, engine=nisa.engine.vector)";
    "            nisa.memset(c_sbuf, value=0.0)";
    "            nisa.dma_copy(c_sbuf[0:m_cur, 0:n_cur], c_hbm[m0:m0 + m_cur, n0:n0 + n_cur])";
    "            nisa.memset(h_sbuf, value=0.0)";
    "            nisa.tensor_tensor(h_sbuf[0:m_cur, 0:n_cur], ab_sbuf[0:m_cur, 0:n_cur], c_sbuf[0:m_cur, 0:n_cur], op=nl.add)";
    "            nisa.activation_reduce(sq_sbuf, op=nl.square, data=h_sbuf, reduce_op=nl.add, reduce_res=part_sum)";
    "            nisa.tensor_tensor(tot_sum, tot_sum, part_sum, op=nl.add)";
    "        nisa.tensor_scalar(rms_sbuf, tot_sum, op0=nl.multiply, operand0=inv_n, op1=nl.add, operand1=eps_val)";
    "        nisa.activation(inv_rms, op=nl.rsqrt, data=rms_sbuf, engine=nisa.engine.scalar)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            if n_tiles > 1:";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(a_raw, value=0.0)";
    "                        nisa.dma_copy(a_raw[0:m_cur, 0:k_cur], a_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(a_raw, a_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    if k_cur < tile_k or n_cur < tile_n:";
    "                        nisa.memset(b_tile, value=0.0)";
    "                        nisa.dma_copy(b_tile[0:k_cur, 0:n_cur], b_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    else:";
    "                        nisa.dma_copy(b_tile, b_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.nc_transpose(dst=t_psum, data=a_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=a_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(c_psum, a_t, b_tile, accumulate=True)";
    "                nisa.tensor_copy(ab_sbuf, c_psum, engine=nisa.engine.vector)";
    "                nisa.memset(c_sbuf, value=0.0)";
    "                nisa.dma_copy(c_sbuf[0:m_cur, 0:n_cur], c_hbm[m0:m0 + m_cur, n0:n0 + n_cur])";
    "                nisa.memset(h_sbuf, value=0.0)";
    "                nisa.tensor_tensor(h_sbuf[0:m_cur, 0:n_cur], ab_sbuf[0:m_cur, 0:n_cur], c_sbuf[0:m_cur, 0:n_cur], op=nl.add)";
    "            nisa.memset(g_sbuf, value=0.0)";
    "            nisa.dma_copy(g_sbuf[0:1, 0:n_cur], w_rms_hbm[0:1, n0:n0 + n_cur])";
    "            nisa.nc_stream_shuffle(dst=g_bcast[0:32, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[32:64, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[64:96, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.nc_stream_shuffle(dst=g_bcast[96:128, 0:512], src=g_sbuf, shuffle_mask=[0] * 32)";
    "            nisa.tensor_scalar(y_sbuf, h_sbuf, op0=nl.multiply, operand0=inv_rms)";
    "            nisa.tensor_tensor(y_sbuf[0:m_cur, 0:n_cur], y_sbuf[0:m_cur, 0:n_cur], g_bcast[0:m_cur, 0:n_cur], op=nl.multiply)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_swiglu_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.swiglu (Pass 3 dual-projection SwiGLU)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, w_gate_hbm, w_up_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    x_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    x_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    w_gate = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    w_up = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    gate_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    up_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    silu_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    out_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    gate_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    up_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                if m_cur < tile_m or k_cur < tile_k:";
    "                    nisa.memset(x_raw, value=0.0)";
    "                    nisa.dma_copy(x_raw[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(x_raw, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                nisa.nc_transpose(dst=t_psum, data=x_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=x_t, src=t_psum, engine=nisa.engine.vector)";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(w_gate, value=0.0)";
    "                    nisa.memset(w_up, value=0.0)";
    "                    nisa.dma_copy(w_gate[0:k_cur, 0:n_cur], w_gate_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    nisa.dma_copy(w_up[0:k_cur, 0:n_cur], w_up_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(w_gate, w_gate_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.dma_copy(w_up, w_up_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                if ki == 0:";
    "                    nisa.nc_matmul(gate_psum, x_t, w_gate, accumulate=False)";
    "                    nisa.nc_matmul(up_psum, x_t, w_up, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(gate_psum, x_t, w_gate, accumulate=True)";
    "                    nisa.nc_matmul(up_psum, x_t, w_up, accumulate=True)";
    "            nisa.tensor_copy(gate_sbuf, gate_psum, engine=nisa.engine.vector)";
    "            nisa.tensor_copy(up_sbuf, up_psum, engine=nisa.engine.vector)";
    "            nisa.activation(silu_sbuf, op=nl.silu, data=gate_sbuf, engine=nisa.engine.scalar)";
    "            nisa.tensor_tensor(silu_sbuf, silu_sbuf, up_sbuf, op=nl.multiply)";
    "            nisa.tensor_copy(out_sbuf, silu_sbuf, engine=nisa.engine.vector)";
    "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], out_sbuf[0:m_cur, 0:n_cur])";
    "    return out_hbm"
  ]).

Definition emit_swiglu_v2_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let k_tiles_nat := ((tkc_k cfg + 127) / 128)%nat in
  let k_hoist_nat := Nat.min (Nat.max k_tiles_nat 1%nat) 48%nat in
  let k_hoist_cols := trn_nat_s (k_hoist_nat * 512)%nat in
  let k_out_tiles_nat := Nat.min (Nat.max ((tkc_k cfg + 511) / 512)%nat 1%nat) 12%nat in
  let wd_chunks_nat := Nat.min (Nat.max ((tkc_n cfg + 127) / 128)%nat 1%nat) 4%nat in
  let wd_cols := trn_nat_s (wd_chunks_nat * k_out_tiles_nat * 512)%nat in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.swiglu (Roofline V2 Pass V2-4: SBUF-resident W_gate/W_up/W_down + dual-engine PSUM drains)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, w_gate_hbm, w_up_hbm, w_down_hbm=None):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    k_out_tiles = (k_total + tile_n - 1) // tile_n";
    "    w_gate_sbuf = nl.ndarray((128, " ++ k_hoist_cols ++ "), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    w_up_sbuf = nl.ndarray((128, " ++ k_hoist_cols ++ "), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 49152%Z ++ ")";
    "    w_down_sbuf = nl.ndarray((128, " ++ wd_cols ++ "), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 98304%Z ++ ")";
    "    x_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 147456%Z ++ ")";
    "    x_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 149504%Z ++ ")";
    "    gate_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 151552%Z ++ ")";
    "    up_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 153600%Z ++ ")";
    "    silu_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 155648%Z ++ ")";
    "    hid_sbuf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 157696%Z ++ ")";
    "    hid_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 159744%Z ++ ")";
    "    out_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 161792%Z ++ ")";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    gate_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    up_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    down_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 6144))";
    "    if w_down_hbm is None:";
    "        out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                c0 = ki * tile_n";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(w_gate_sbuf[0:128, c0:c0 + tile_n], value=0.0)";
    "                    nisa.memset(w_up_sbuf[0:128, c0:c0 + tile_n], value=0.0)";
    "                    nisa.dma_copy(w_gate_sbuf[0:k_cur, c0:c0 + n_cur], w_gate_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    nisa.dma_copy(w_up_sbuf[0:k_cur, c0:c0 + n_cur], w_up_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(w_gate_sbuf[0:128, c0:c0 + tile_n], w_gate_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.dma_copy(w_up_sbuf[0:128, c0:c0 + tile_n], w_up_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "            for mi in nl.affine_range(m_tiles):";
    "                m0 = mi * tile_m";
    "                m_cur = min(tile_m, m_total - m0)";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    c0 = ki * tile_n";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(x_raw, value=0.0)";
    "                        nisa.dma_copy(x_raw[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(x_raw, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    nisa.nc_transpose(dst=t_psum, data=x_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=x_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(gate_psum, x_t, w_gate_sbuf[0:128, c0:c0 + tile_n], accumulate=False)";
    "                        nisa.nc_matmul(up_psum, x_t, w_up_sbuf[0:128, c0:c0 + tile_n], accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(gate_psum, x_t, w_gate_sbuf[0:128, c0:c0 + tile_n], accumulate=True)";
    "                        nisa.nc_matmul(up_psum, x_t, w_up_sbuf[0:128, c0:c0 + tile_n], accumulate=True)";
    "                nisa.tensor_copy(gate_sbuf, gate_psum, engine=nisa.engine.vector)";
    "                nisa.activation(up_sbuf, op=nl.copy, data=up_psum, scale=1.0, engine=nisa.engine.scalar)";
    "                nisa.activation(silu_sbuf, op=nl.silu, data=gate_sbuf, engine=nisa.engine.scalar)";
    "                nisa.tensor_tensor(silu_sbuf, silu_sbuf, up_sbuf, op=nl.multiply)";
    "                nisa.tensor_copy(out_sbuf, silu_sbuf, engine=nisa.engine.vector)";
    "                nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], out_sbuf[0:m_cur, 0:n_cur])";
    "        return out_hbm";
    "    else:";
    "        down_hbm = nl.ndarray((m_total, k_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            d_chunks = (n_cur + 127) // 128";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                c0 = ki * tile_n";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(w_gate_sbuf[0:128, c0:c0 + tile_n], value=0.0)";
    "                    nisa.memset(w_up_sbuf[0:128, c0:c0 + tile_n], value=0.0)";
    "                    nisa.dma_copy(w_gate_sbuf[0:k_cur, c0:c0 + n_cur], w_gate_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                    nisa.dma_copy(w_up_sbuf[0:k_cur, c0:c0 + n_cur], w_up_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(w_gate_sbuf[0:128, c0:c0 + tile_n], w_gate_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                    nisa.dma_copy(w_up_sbuf[0:128, c0:c0 + tile_n], w_up_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "            for ci in nl.affine_range(d_chunks):";
    "                r0 = n0 + ci * 128";
    "                r_cur = min(128, n_total - r0)";
    "                for ko in nl.affine_range(k_out_tiles):";
    "                    ko0 = ko * tile_n";
    "                    ko_cur = min(tile_n, k_total - ko0)";
    "                    c0 = (ci * k_out_tiles + ko) * tile_n";
    "                    nisa.memset(w_down_sbuf[0:128, c0:c0 + tile_n], value=0.0)";
    "                    nisa.dma_copy(w_down_sbuf[0:r_cur, c0:c0 + ko_cur], w_down_hbm[r0:r0 + r_cur, ko0:ko0 + ko_cur])";
    "            for mi in nl.affine_range(m_tiles):";
    "                m0 = mi * tile_m";
    "                m_cur = min(tile_m, m_total - m0)";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    c0 = ki * tile_n";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(x_raw, value=0.0)";
    "                        nisa.dma_copy(x_raw[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(x_raw, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    nisa.nc_transpose(dst=t_psum, data=x_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=x_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(gate_psum, x_t, w_gate_sbuf[0:128, c0:c0 + tile_n], accumulate=False)";
    "                        nisa.nc_matmul(up_psum, x_t, w_up_sbuf[0:128, c0:c0 + tile_n], accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(gate_psum, x_t, w_gate_sbuf[0:128, c0:c0 + tile_n], accumulate=True)";
    "                        nisa.nc_matmul(up_psum, x_t, w_up_sbuf[0:128, c0:c0 + tile_n], accumulate=True)";
    "                nisa.tensor_copy(gate_sbuf, gate_psum, engine=nisa.engine.vector)";
    "                nisa.activation(up_sbuf, op=nl.copy, data=up_psum, scale=1.0, engine=nisa.engine.scalar)";
    "                nisa.activation(silu_sbuf, op=nl.silu, data=gate_sbuf, engine=nisa.engine.scalar)";
    "                nisa.tensor_tensor(silu_sbuf, silu_sbuf, up_sbuf, op=nl.multiply)";
    "                nisa.tensor_copy(hid_sbuf, silu_sbuf, engine=nisa.engine.vector)";
    "                for ko in nl.affine_range(k_out_tiles):";
    "                    ko0 = ko * tile_n";
    "                    ko_cur = min(tile_n, k_total - ko0)";
    "                    for ci in nl.affine_range(d_chunks):";
    "                        c0 = (ci * k_out_tiles + ko) * tile_n";
    "                        nisa.nc_transpose(dst=t_psum, data=hid_sbuf[0:128, ci * 128:(ci + 1) * 128], engine=nisa.engine.tensor)  # non-bit-exact";
    "                        nisa.tensor_copy(dst=hid_t, src=t_psum, engine=nisa.engine.vector)";
    "                        if ci == 0:";
    "                            nisa.nc_matmul(down_psum, hid_t, w_down_sbuf[0:128, c0:c0 + tile_n], accumulate=False)";
    "                        else:";
    "                            nisa.nc_matmul(down_psum, hid_t, w_down_sbuf[0:128, c0:c0 + tile_n], accumulate=True)";
    "                    if (mi + ko) % 2 == 0:";
    "                        nisa.tensor_copy(silu_sbuf, down_psum, engine=nisa.engine.vector)";
    "                    else:";
    "                        nisa.activation(silu_sbuf, op=nl.copy, data=down_psum, scale=1.0, engine=nisa.engine.scalar)";
    "                    if ni > 0:";
    "                        nisa.memset(up_sbuf, value=0.0)";
    "                        nisa.dma_copy(up_sbuf[0:m_cur, 0:ko_cur], down_hbm[m0:m0 + m_cur, ko0:ko0 + ko_cur])";
    "                        nisa.tensor_tensor(silu_sbuf, silu_sbuf, up_sbuf, op=nl.add)";
    "                    nisa.tensor_copy(out_sbuf, silu_sbuf, engine=nisa.engine.vector)";
    "                    nisa.dma_copy(down_hbm[m0:m0 + m_cur, ko0:ko0 + ko_cur], out_sbuf[0:m_cur, 0:ko_cur])";
    "        return down_hbm"
  ]).

Definition emit_lora_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ks := trn_nat_s (tkc_k cfg) in
  let rs := trn_nat_s (tkc_rank cfg) in
  let out_dt := trn_out_dtype_str cfg in
  trn_lines (trn_header "trn.lora (Pass 4 fused low-rank LoRA)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, w_hbm, a_hbm, b_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    k_total = " ++ ks;
    "    rank_total = " ++ rs;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_k = 128";
    "    tile_n = 512";
    "    tile_r = 128";
    "    x_raw = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    x_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    a_tile = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    h_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1536%Z ++ ")";
    "    h_t = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    b_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    w_tile = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    out_sbuf = nl.ndarray((128, 512), dtype=" ++ out_dt ++ ", buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    h_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    y_psum = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    k_tiles = (k_total + tile_k - 1) // tile_k";
    "    r_tiles = (rank_total + tile_r - 1) // tile_r";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            for ri in nl.affine_range(r_tiles):";
    "                r0 = ri * tile_r";
    "                r_cur = min(tile_r, rank_total - r0)";
    "                for ki in nl.affine_range(k_tiles):";
    "                    k0 = ki * tile_k";
    "                    k_cur = min(tile_k, k_total - k0)";
    "                    if m_cur < tile_m or k_cur < tile_k:";
    "                        nisa.memset(x_raw, value=0.0)";
    "                        nisa.dma_copy(x_raw[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                    else:";
    "                        nisa.dma_copy(x_raw, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                    if k_cur < tile_k or r_cur < tile_r:";
    "                        nisa.memset(a_tile, value=0.0)";
    "                        nisa.dma_copy(a_tile[0:k_cur, 0:r_cur], a_hbm[k0:k0 + k_cur, r0:r0 + r_cur])";
    "                    else:";
    "                        nisa.dma_copy(a_tile, a_hbm[k0:k0 + tile_k, r0:r0 + tile_r])";
    "                    nisa.nc_transpose(dst=t_psum, data=x_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                    nisa.tensor_copy(dst=x_t, src=t_psum, engine=nisa.engine.vector)";
    "                    if ki == 0:";
    "                        nisa.nc_matmul(h_psum, x_t, a_tile, accumulate=False)";
    "                    else:";
    "                        nisa.nc_matmul(h_psum, x_t, a_tile, accumulate=True)";
    "                nisa.tensor_copy(h_sbuf, h_psum, engine=nisa.engine.vector)";
    "                nisa.nc_transpose(dst=t_psum, data=h_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=h_t, src=t_psum, engine=nisa.engine.vector)";
    "                if r_cur < tile_r or n_cur < tile_n:";
    "                    nisa.memset(b_tile, value=0.0)";
    "                    nisa.dma_copy(b_tile[0:r_cur, 0:n_cur], b_hbm[r0:r0 + r_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(b_tile, b_hbm[r0:r0 + tile_r, n0:n0 + tile_n])";
    "                if ri == 0:";
    "                    nisa.nc_matmul(y_psum, h_t, b_tile, accumulate=False)";
    "                else:";
    "                    nisa.nc_matmul(y_psum, h_t, b_tile, accumulate=True)";
    "            for ki in nl.affine_range(k_tiles):";
    "                k0 = ki * tile_k";
    "                k_cur = min(tile_k, k_total - k0)";
    "                if m_cur < tile_m or k_cur < tile_k:";
    "                    nisa.memset(x_raw, value=0.0)";
    "                    nisa.dma_copy(x_raw[0:m_cur, 0:k_cur], x_hbm[m0:m0 + m_cur, k0:k0 + k_cur])";
    "                else:";
    "                    nisa.dma_copy(x_raw, x_hbm[m0:m0 + tile_m, k0:k0 + tile_k])";
    "                if k_cur < tile_k or n_cur < tile_n:";
    "                    nisa.memset(w_tile, value=0.0)";
    "                    nisa.dma_copy(w_tile[0:k_cur, 0:n_cur], w_hbm[k0:k0 + k_cur, n0:n0 + n_cur])";
    "                else:";
    "                    nisa.dma_copy(w_tile, w_hbm[k0:k0 + tile_k, n0:n0 + tile_n])";
    "                nisa.nc_transpose(dst=t_psum, data=x_raw, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=x_t, src=t_psum, engine=nisa.engine.vector)";
    "                nisa.nc_matmul(y_psum, x_t, w_tile, accumulate=True)";
    "            nisa.tensor_copy(out_sbuf, y_psum, engine=nisa.engine.vector)";
    "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], out_sbuf[0:m_cur, 0:n_cur])";
    "    return out_hbm"
  ]).

Definition emit_gqa_causal_sdpa_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let bs := trn_nat_s (tkc_batch cfg) in
  let nqhs := trn_nat_s (tkc_n_q_heads cfg) in
  let nkvhs := trn_nat_s (tkc_n_kv_heads cfg) in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let ds := trn_nat_s (tkc_k cfg) in
  let kvws := trn_nat_s (tkc_kv_w cfg) in
  let causal_s := if tkc_causal cfg then "True" else "False" in
  let sn := trn_z_s (tkc_scale_num cfg) in
  let sd := trn_z_s (tkc_scale_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    o_bf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 32768%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "                nisa.tensor_copy(o_bf[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], engine=nisa.engine.vector)";
        "                nisa.dma_copy(out_hbm[bi, qh, m0:m0 + m_len, 0:d_head], o_bf[0:m_len, 0:d_head])" ]
    else
      [ "                nisa.dma_copy(out_hbm[bi, qh, m0:m0 + m_len, 0:d_head], o_acc[0:m_len, 0:d_head])" ] in
  trn_lines (trn_header "trn.gqa_causal_sdpa (Pass 5 wide-KV GQA & causal SDPA)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(q_hbm, k_hbm, v_hbm):";
    "    batch_size = " ++ bs;
    "    n_q_heads = " ++ nqhs;
    "    n_kv_heads = " ++ nkvhs;
    "    group_size = n_q_heads // n_kv_heads";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    d_head = " ++ ds;
    "    kv_w = " ++ kvws;
    "    is_causal = " ++ causal_s;
    "    out_hbm = nl.ndarray((batch_size, n_q_heads, m_total, d_head), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    scale = float(" ++ sn ++ ") / float(" ++ sd ++ ")";
    "    tile_m = 128";
    "    sub_n = 128";
    "    num_subs = kv_w // sub_n";
    "    q_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    q_t_sbuf = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 512%Z ++ ")";
    "    k_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    k_t_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 1536%Z ++ ")";
    "    v_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    p_t_sub = nl.ndarray((128, 128), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 2560%Z ++ ")";
    "    pv_sbuf = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    o_acc = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    s_sbuf = nl.ndarray((128, kv_w), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    p_bf = nl.ndarray((128, kv_w), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 16384%Z ++ ")";
    "    m_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24576%Z ++ ")";
    "    m_cur = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24640%Z ++ ")";
    "    m_new = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24704%Z ++ ")";
    "    m_diff = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24768%Z ++ ")";
    "    alpha = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24832%Z ++ ")";
    "    l_tile = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24896%Z ++ ")";
    "    l_run = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 24960%Z ++ ")";
    "    inv_l = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 25024%Z ++ ")";
    "    neg_m = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 25088%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    s_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 0))";
    "    pv_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 2048))";
    "    t_psum = nl.ndarray((128, 128), dtype=nl.float32, buffer=nl.psum, address=(0, 4096))";
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + kv_w - 1) // kv_w";
    "    for bi in nl.affine_range(batch_size):";
    "        for qh in nl.affine_range(n_q_heads):";
    "            kvh = qh // group_size";
    "            for mi in nl.affine_range(m_tiles):";
    "                m0 = mi * tile_m";
    "                m_len = min(tile_m, m_total - m0)";
    "                nisa.memset(q_sbuf, value=0.0)";
    "                nisa.dma_copy(q_sbuf[0:m_len, 0:d_head], q_hbm[bi, qh, m0:m0 + m_len, 0:d_head])";
    "                nisa.nc_transpose(dst=t_psum, data=q_sbuf, engine=nisa.engine.tensor)  # non-bit-exact";
    "                nisa.tensor_copy(dst=q_t_sbuf, src=t_psum, engine=nisa.engine.vector)";
    "                nisa.memset(m_run, value=-1e30)";
    "                nisa.memset(l_run, value=0.0)";
    "                nisa.memset(o_acc, value=0.0)";
    "                for ni in nl.affine_range(n_tiles):";
    "                    n0 = ni * kv_w";
    "                    n_len = min(kv_w, n_total - n0)";
    "                    if is_causal and n0 > m0 + m_len - 1:";
    "                        continue";
    "                    nisa.memset(s_sbuf, value=-1e30)";
    "                    for j in range(num_subs):";
    "                        sub_n0 = n0 + j * sub_n";
    "                        if sub_n0 >= n_total:";
    "                            break";
    "                        sub_len = min(sub_n, n_total - sub_n0)";
    "                        nisa.memset(k_sub, value=0.0)";
    "                        nisa.dma_copy(k_sub[0:sub_len, 0:d_head], k_hbm[bi, kvh, sub_n0:sub_n0 + sub_len, 0:d_head])";
    "                        nisa.nc_transpose(dst=t_psum, data=k_sub, engine=nisa.engine.tensor)  # non-bit-exact";
    "                        nisa.tensor_copy(dst=k_t_sub, src=t_psum, engine=nisa.engine.vector)";
    "                        nisa.nc_matmul(s_psum, q_t_sbuf, k_t_sub, accumulate=False)";
    "                        nisa.tensor_copy(s_sbuf[0:128, j * sub_n:(j + 1) * sub_n], s_psum, engine=nisa.engine.vector)";
    "                    nisa.tensor_scalar(s_sbuf, s_sbuf, op0=nl.multiply, operand0=scale)";
    "                    if n_len < kv_w:";
    "                        nisa.memset(s_sbuf[0:tile_m, n_len:kv_w], value=-1e30)";
    "                    if is_causal and n0 + n_len - 1 > m0:";
    "                        for r in range(m_len):";
    "                            c_start = (m0 + r + 1) - n0";
    "                            if c_start < 0:";
    "                                c_start = 0";
    "                            if c_start < kv_w:";
    "                                nisa.memset(s_sbuf[r:r + 1, c_start:kv_w], value=-1e30)";
    "                    nisa.tensor_reduce(m_cur, op=nl.max, data=s_sbuf, axis=1, keepdims=True)";
    "                    nisa.tensor_tensor(m_new, m_run, m_cur, op=nl.maximum)";
    "                    nisa.tensor_tensor(m_diff, m_run, m_new, op=nl.subtract)";
    "                    nisa.activation(alpha, op=nl.exp, data=m_diff, engine=nisa.engine.scalar)";
    "                    nisa.tensor_scalar(dst=neg_m, data=m_new, op0=nl.multiply, operand0=-1.0)";
    "                    nisa.activation(dst=s_sbuf, op=nl.exp, data=s_sbuf, bias=neg_m, engine=nisa.engine.scalar)";
    "                    if n_len < kv_w:";
    "                        nisa.memset(s_sbuf[0:tile_m, n_len:kv_w], value=0.0)";
    "                    if is_causal and n0 + n_len - 1 > m0:";
    "                        for r in range(m_len):";
    "                            c_start = (m0 + r + 1) - n0";
    "                            if c_start < 0:";
    "                                c_start = 0";
    "                            if c_start < kv_w:";
    "                                nisa.memset(s_sbuf[r:r + 1, c_start:kv_w], value=0.0)";
    "                    nisa.tensor_reduce(l_tile, op=nl.add, data=s_sbuf, axis=1, keepdims=True)";
    "                    nisa.tensor_tensor(l_run, l_run, alpha, op=nl.multiply)";
    "                    nisa.tensor_tensor(l_run, l_run, l_tile, op=nl.add)";
    "                    nisa.tensor_copy(m_run, m_new, engine=nisa.engine.vector)";
    "                    nisa.tensor_copy(p_bf, s_sbuf, engine=nisa.engine.vector)";
    "                    first_pv = True";
    "                    for j in range(num_subs):";
    "                        sub_n0 = n0 + j * sub_n";
    "                        if sub_n0 >= n_total:";
    "                            break";
    "                        sub_len = min(sub_n, n_total - sub_n0)";
    "                        p_sub = p_bf[0:128, j * sub_n:(j + 1) * sub_n]";
    "                        nisa.nc_transpose(dst=t_psum, data=p_sub, engine=nisa.engine.tensor)  # non-bit-exact";
    "                        nisa.tensor_copy(dst=p_t_sub, src=t_psum, engine=nisa.engine.vector)";
    "                        nisa.memset(v_sub, value=0.0)";
    "                        nisa.dma_copy(v_sub[0:sub_len, 0:d_head], v_hbm[bi, kvh, sub_n0:sub_n0 + sub_len, 0:d_head])";
    "                        if first_pv:";
    "                            nisa.nc_matmul(pv_psum, p_t_sub, v_sub, accumulate=False)";
    "                            first_pv = False";
    "                        else:";
    "                            nisa.nc_matmul(pv_psum, p_t_sub, v_sub, accumulate=True)";
    "                    nisa.tensor_copy(pv_sbuf, pv_psum, engine=nisa.engine.vector)";
    "                    nisa.tensor_scalar(o_acc, o_acc, op0=nl.multiply, operand0=alpha)";
    "                    nisa.tensor_tensor(o_acc, o_acc, pv_sbuf, op=nl.add)";
    "                nisa.reciprocal(inv_l[0:m_len, 0:1], l_run[0:m_len, 0:1])";
    "                nisa.tensor_scalar(o_acc[0:m_len, 0:d_head], o_acc[0:m_len, 0:d_head], op0=nl.multiply, operand0=inv_l[0:m_len, 0:1])"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_silu_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(y_bf[0:m_cur, 0:n_cur], y_tile[0:m_cur, 0:n_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_bf[0:m_cur, 0:n_cur])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, n0:n0 + n_cur], y_tile[0:m_cur, 0:n_cur])" ] in
  trn_lines (trn_header "trn.silu (Pass 6 0-PSUM 2-stage SBUF streaming)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm):";
    "    m_total = " ++ ms;
    "    n_total = " ++ ns;
    "    out_hbm = nl.ndarray((m_total, n_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_n = 512";
    "    x_s0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    y_s0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    x_s1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    y_s1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    x_stages = [x_s0, x_s1]";
    "    y_stages = [y_s0, y_s1]"
  ] ++ bf16_alloc ++ [
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    n_tiles = (n_total + tile_n - 1) // tile_n";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for ni in nl.affine_range(n_tiles):";
    "            n0 = ni * tile_n";
    "            n_cur = min(tile_n, n_total - n0)";
    "            stage = tile_idx % 2";
    "            tile_idx = tile_idx + 1";
    "            x_tile = x_stages[stage]";
    "            y_tile = y_stages[stage]";
    "            if m_cur < tile_m or n_cur < tile_n:";
    "                nisa.memset(x_tile, value=0.0)";
    "                nisa.dma_copy(x_tile[0:m_cur, 0:n_cur], x_hbm[m0:m0 + m_cur, n0:n0 + n_cur])";
    "            else:";
    "                nisa.dma_copy(x_tile, x_hbm[m0:m0 + tile_m, n0:n0 + tile_n])";
    "            nisa.activation(y_tile, op=nl.silu, data=x_tile, engine=nisa.engine.scalar)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_rope_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ds := trn_nat_s (tkc_n cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y_lo_bf = nl.ndarray((128, 256), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 16384%Z ++ ")";
        "    y_hi_bf = nl.ndarray((128, 256), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 16896%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(y_lo_bf[0:m_cur, 0:h_cur], y_lo[0:m_cur, 0:h_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(y_hi_bf[0:m_cur, 0:h_cur], y_hi[0:m_cur, 0:h_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, h0:h0 + h_cur], y_lo_bf[0:m_cur, 0:h_cur])";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, half_d + h0:half_d + h0 + h_cur], y_hi_bf[0:m_cur, 0:h_cur])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, h0:h0 + h_cur], y_lo[0:m_cur, 0:h_cur])";
        "            nisa.dma_copy(out_hbm[m0:m0 + m_cur, half_d + h0:half_d + h0 + h_cur], y_hi[0:m_cur, 0:h_cur])" ] in
  trn_lines (trn_header "trn.rope (Pass 6 0-PSUM 2-stage SBUF streaming RoPE)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, cos_hbm, sin_hbm):";
    "    m_total = " ++ ms;
    "    d_total = " ++ ds;
    "    half_d = d_total // 2";
    "    out_hbm = nl.ndarray((m_total, d_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_m = 128";
    "    tile_h = 256";
    "    x_lo_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    x_hi_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 1024%Z ++ ")";
    "    cos_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    sin_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 3072%Z ++ ")";
    "    t1_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    t2_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 5120%Z ++ ")";
    "    y_lo_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    y_hi_0 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 7168%Z ++ ")";
    "    x_lo_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    x_hi_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 9216%Z ++ ")";
    "    cos_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    sin_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 11264%Z ++ ")";
    "    t1_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
    "    t2_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 13312%Z ++ ")";
    "    y_lo_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")";
    "    y_hi_1 = nl.ndarray((128, 256), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 15360%Z ++ ")";
    "    x_lo_st = [x_lo_0, x_lo_1]";
    "    x_hi_st = [x_hi_0, x_hi_1]";
    "    cos_st = [cos_0, cos_1]";
    "    sin_st = [sin_0, sin_1]";
    "    t1_st = [t1_0, t1_1]";
    "    t2_st = [t2_0, t2_1]";
    "    y_lo_st = [y_lo_0, y_lo_1]";
    "    y_hi_st = [y_hi_0, y_hi_1]"
  ] ++ bf16_alloc ++ [
    "    m_tiles = (m_total + tile_m - 1) // tile_m";
    "    h_tiles = (half_d + tile_h - 1) // tile_h";
    "    tile_idx = 0";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * tile_m";
    "        m_cur = min(tile_m, m_total - m0)";
    "        for hi in nl.affine_range(h_tiles):";
    "            h0 = hi * tile_h";
    "            h_cur = min(tile_h, half_d - h0)";
    "            stage = tile_idx % 2";
    "            tile_idx = tile_idx + 1";
    "            x_lo = x_lo_st[stage]";
    "            x_hi = x_hi_st[stage]";
    "            c_t = cos_st[stage]";
    "            s_t = sin_st[stage]";
    "            t1 = t1_st[stage]";
    "            t2 = t2_st[stage]";
    "            y_lo = y_lo_st[stage]";
    "            y_hi = y_hi_st[stage]";
    "            nisa.memset(x_lo, value=0.0)";
    "            nisa.memset(x_hi, value=0.0)";
    "            nisa.memset(c_t, value=0.0)";
    "            nisa.memset(s_t, value=0.0)";
    "            nisa.dma_copy(x_lo[0:m_cur, 0:h_cur], x_hbm[m0:m0 + m_cur, h0:h0 + h_cur])";
    "            nisa.dma_copy(x_hi[0:m_cur, 0:h_cur], x_hbm[m0:m0 + m_cur, half_d + h0:half_d + h0 + h_cur])";
    "            nisa.dma_copy(c_t[0:m_cur, 0:h_cur], cos_hbm[m0:m0 + m_cur, h0:h0 + h_cur])";
    "            nisa.dma_copy(s_t[0:m_cur, 0:h_cur], sin_hbm[m0:m0 + m_cur, h0:h0 + h_cur])";
    "            nisa.tensor_tensor(t1, x_lo, c_t, op=nl.multiply)";
    "            nisa.tensor_tensor(t2, x_hi, s_t, op=nl.multiply)";
    "            nisa.tensor_tensor(y_lo, t1, t2, op=nl.subtract)";
    "            nisa.tensor_tensor(t1, x_lo, s_t, op=nl.multiply)";
    "            nisa.tensor_tensor(t2, x_hi, c_t, op=nl.multiply)";
    "            nisa.tensor_tensor(y_hi, t1, t2, op=nl.add)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_rope_v2_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ds := trn_nat_s (tkc_n cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    y0_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 16384%Z ++ ")";
        "    y1_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 17408%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(y0_bf[0:c0_cur, 0:h_cur], y0_pack[0:c0_cur, 0:h_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(y1_bf[0:c0_cur, 0:h_cur], y1_pack[0:c0_cur, 0:h_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(out_hbm[m0:m0 + c0_cur, h0:h0 + h_cur], y0_bf[0:c0_cur, 0:h_cur])";
        "            nisa.dma_copy(out_hbm[m0:m0 + c0_cur, half_d + h0:half_d + h0 + h_cur], y1_bf[0:c0_cur, 0:h_cur])";
        "            if c1_cur > 0:";
        "                nisa.tensor_copy(y0_bf[64:64 + c1_cur, 0:h_cur], y0_pack[64:64 + c1_cur, 0:h_cur], engine=nisa.engine.vector)";
        "                nisa.tensor_copy(y1_bf[64:64 + c1_cur, 0:h_cur], y1_pack[64:64 + c1_cur, 0:h_cur], engine=nisa.engine.vector)";
        "                nisa.dma_copy(out_hbm[m0 + 64:m0 + 64 + c1_cur, h0:h0 + h_cur], y0_bf[64:64 + c1_cur, 0:h_cur])";
        "                nisa.dma_copy(out_hbm[m0 + 64:m0 + 64 + c1_cur, half_d + h0:half_d + h0 + h_cur], y1_bf[64:64 + c1_cur, 0:h_cur])" ]
    else
      [ "            nisa.dma_copy(out_hbm[m0:m0 + c0_cur, h0:h0 + h_cur], y0_pack[0:c0_cur, 0:h_cur])";
        "            nisa.dma_copy(out_hbm[m0:m0 + c0_cur, half_d + h0:half_d + h0 + h_cur], y1_pack[0:c0_cur, 0:h_cur])";
        "            if c1_cur > 0:";
        "                nisa.dma_copy(out_hbm[m0 + 64:m0 + 64 + c1_cur, h0:h0 + h_cur], y0_pack[64:64 + c1_cur, 0:h_cur])";
        "                nisa.dma_copy(out_hbm[m0 + 64:m0 + 64 + c1_cur, half_d + h0:half_d + h0 + h_cur], y1_pack[64:64 + c1_cur, 0:h_cur])" ] in
  trn_lines (trn_header "trn.rope (Roofline V2 Pass V2-3: 128-partition packed RoPE)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(x_hbm, cos_hbm, sin_hbm):";
    "    m_total = " ++ ms;
    "    d_total = " ++ ds;
    "    half_d = d_total // 2";
    "    out_hbm = nl.ndarray((m_total, d_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    pack_p = 128";
    "    chunk_p = 64";
    "    tile_l = 512";
    "    x0_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    x1_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    cos_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    sin_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    tmp0 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    tmp1 = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")";
    "    y0_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
    "    y1_pack = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    m_tiles = (m_total + pack_p - 1) // pack_p";
    "    h_tiles = (half_d + tile_l - 1) // tile_l";
    "    for mi in nl.affine_range(m_tiles):";
    "        m0 = mi * pack_p";
    "        m_cur = min(pack_p, m_total - m0)";
    "        c0_cur = min(chunk_p, m_cur)";
    "        c1_cur = max(0, m_cur - chunk_p)";
    "        for hi in nl.affine_range(h_tiles):";
    "            h0 = hi * tile_l";
    "            h_cur = min(tile_l, half_d - h0)";
    "            nisa.memset(x0_pack, value=0.0)";
    "            nisa.memset(x1_pack, value=0.0)";
    "            nisa.memset(cos_pack, value=0.0)";
    "            nisa.memset(sin_pack, value=0.0)";
    "            nisa.dma_copy(x0_pack[0:c0_cur, 0:h_cur], x_hbm[m0:m0 + c0_cur, h0:h0 + h_cur])";
    "            nisa.dma_copy(x1_pack[0:c0_cur, 0:h_cur], x_hbm[m0:m0 + c0_cur, half_d + h0:half_d + h0 + h_cur])";
    "            nisa.dma_copy(cos_pack[0:c0_cur, 0:h_cur], cos_hbm[m0:m0 + c0_cur, h0:h0 + h_cur])";
    "            nisa.dma_copy(sin_pack[0:c0_cur, 0:h_cur], sin_hbm[m0:m0 + c0_cur, h0:h0 + h_cur])";
    "            if c1_cur > 0:";
    "                nisa.dma_copy(x0_pack[64:64 + c1_cur, 0:h_cur], x_hbm[m0 + 64:m0 + 64 + c1_cur, h0:h0 + h_cur])";
    "                nisa.dma_copy(x1_pack[64:64 + c1_cur, 0:h_cur], x_hbm[m0 + 64:m0 + 64 + c1_cur, half_d + h0:half_d + h0 + h_cur])";
    "                nisa.dma_copy(cos_pack[64:64 + c1_cur, 0:h_cur], cos_hbm[m0 + 64:m0 + 64 + c1_cur, h0:h0 + h_cur])";
    "                nisa.dma_copy(sin_pack[64:64 + c1_cur, 0:h_cur], sin_hbm[m0 + 64:m0 + 64 + c1_cur, h0:h0 + h_cur])";
    "            nisa.tensor_tensor(tmp0, x0_pack, cos_pack, op=nl.multiply)";
    "            nisa.tensor_tensor(tmp1, x1_pack, sin_pack, op=nl.multiply)";
    "            nisa.tensor_tensor(y0_pack, tmp0, tmp1, op=nl.subtract)";
    "            nisa.tensor_tensor(tmp0, x0_pack, sin_pack, op=nl.multiply)";
    "            nisa.tensor_tensor(tmp1, x1_pack, cos_pack, op=nl.multiply)";
    "            nisa.tensor_tensor(y1_pack, tmp0, tmp1, op=nl.add)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_adamw_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    p_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
        "    m_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 13312%Z ++ ")";
        "    v_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(p_bf[0:r_cur, 0:c_cur], p_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(m_bf[0:r_cur, 0:c_cur], m_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(v_bf[0:r_cur, 0:c_cur], v_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(p_out[r0:r0 + r_cur, c0:c0 + c_cur], p_bf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(m_out[r0:r0 + r_cur, c0:c0 + c_cur], m_bf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(v_out[r0:r0 + r_cur, c0:c0 + c_cur], v_bf[0:r_cur, 0:c_cur])" ]
    else
      [ "            nisa.dma_copy(p_out[r0:r0 + r_cur, c0:c0 + c_cur], p_sbuf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(m_out[r0:r0 + r_cur, c0:c0 + c_cur], m_sbuf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(v_out[r0:r0 + r_cur, c0:c0 + c_cur], v_sbuf[0:r_cur, 0:c_cur])" ] in
  trn_lines (trn_header "trn.adamw (Pass 6 0-PSUM in-place SBUF streaming with 128-row tail peeling)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(p_hbm, g_hbm, m_hbm, v_hbm, lr, beta1, beta2, wd, bc1, bc2):";
    "    r_total = " ++ ms;
    "    c_total = " ++ ns;
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    p_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    m_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    v_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_r = 128";
    "    tile_c = 512";
    "    p_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    g_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    m_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    v_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    tmp_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    tmp2_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    r_tiles = (r_total + tile_r - 1) // tile_r";
    "    c_tiles = (c_total + tile_c - 1) // tile_c";
    "    decay = 1.0 - lr * wd";
    "    inv_bc1 = 1.0 / bc1";
    "    inv_bc2 = 1.0 / bc2";
    "    one_minus_b1 = 1.0 - beta1";
    "    one_minus_b2 = 1.0 - beta2";
    "    for ri in nl.affine_range(r_tiles):";
    "        r0 = ri * tile_r";
    "        r_cur = min(tile_r, r_total - r0)";
    "        for ci in nl.affine_range(c_tiles):";
    "            c0 = ci * tile_c";
    "            c_cur = min(tile_c, c_total - c0)";
    "            if r_cur < tile_r or c_cur < tile_c:";
    "                nisa.memset(p_sbuf, value=0.0)";
    "                nisa.memset(g_sbuf, value=0.0)";
    "                nisa.memset(m_sbuf, value=0.0)";
    "                nisa.memset(v_sbuf, value=0.0)";
    "                nisa.dma_copy(p_sbuf[0:r_cur, 0:c_cur], p_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(g_sbuf[0:r_cur, 0:c_cur], g_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(m_sbuf[0:r_cur, 0:c_cur], m_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(v_sbuf[0:r_cur, 0:c_cur], v_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "            else:";
    "                nisa.dma_copy(p_sbuf, p_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(g_sbuf, g_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(m_sbuf, m_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(v_sbuf, v_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "            nisa.tensor_scalar(m_sbuf, m_sbuf, op0=nl.multiply, operand0=beta1)";
    "            nisa.tensor_scalar(tmp_sbuf, g_sbuf, op0=nl.multiply, operand0=one_minus_b1)";
    "            nisa.tensor_tensor(m_sbuf, m_sbuf, tmp_sbuf, op=nl.add)";
    "            nisa.tensor_tensor(tmp_sbuf, g_sbuf, g_sbuf, op=nl.multiply)";
    "            nisa.tensor_scalar(tmp_sbuf, tmp_sbuf, op0=nl.multiply, operand0=one_minus_b2)";
    "            nisa.tensor_scalar(v_sbuf, v_sbuf, op0=nl.multiply, operand0=beta2)";
    "            nisa.tensor_tensor(v_sbuf, v_sbuf, tmp_sbuf, op=nl.add)";
    "            nisa.tensor_scalar(tmp2_sbuf, v_sbuf, op0=nl.multiply, operand0=inv_bc2, op1=nl.add, operand1=eps_val)";
    "            nisa.activation(tmp2_sbuf, op=nl.rsqrt, data=tmp2_sbuf, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(tmp_sbuf, m_sbuf, op0=nl.multiply, operand0=lr * inv_bc1)";
    "            nisa.tensor_tensor(tmp_sbuf, tmp_sbuf, tmp2_sbuf, op=nl.multiply)";
    "            nisa.tensor_scalar(p_sbuf, p_sbuf, op0=nl.multiply, operand0=decay)";
    "            nisa.tensor_tensor(p_sbuf, p_sbuf, tmp_sbuf, op=nl.subtract)"
  ] ++ store_lines ++ [
    "    return p_out, m_out, v_out"
  ]).

Definition emit_adamw_v2_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ms := trn_nat_s (tkc_m cfg) in
  let ns := trn_nat_s (tkc_n cfg) in
  let en := trn_z_s (tkc_eps_num cfg) in
  let ed := trn_z_s (tkc_eps_den cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    p_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 12288%Z ++ ")";
        "    m_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 13312%Z ++ ")";
        "    v_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 14336%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "            nisa.tensor_copy(p_bf[0:r_cur, 0:c_cur], p_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(m_bf[0:r_cur, 0:c_cur], m_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.tensor_copy(v_bf[0:r_cur, 0:c_cur], v_sbuf[0:r_cur, 0:c_cur], engine=nisa.engine.vector)";
        "            nisa.dma_copy(p_out[r0:r0 + r_cur, c0:c0 + c_cur], p_bf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(m_out[r0:r0 + r_cur, c0:c0 + c_cur], m_bf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(v_out[r0:r0 + r_cur, c0:c0 + c_cur], v_bf[0:r_cur, 0:c_cur])" ]
    else
      [ "            nisa.dma_copy(p_out[r0:r0 + r_cur, c0:c0 + c_cur], p_sbuf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(m_out[r0:r0 + r_cur, c0:c0 + c_cur], m_sbuf[0:r_cur, 0:c_cur])";
        "            nisa.dma_copy(v_out[r0:r0 + r_cur, c0:c0 + c_cur], v_sbuf[0:r_cur, 0:c_cur])" ] in
  trn_lines (trn_header "trn.adamw (Roofline V2 Pass V2-2: Scalar Engine offloaded square/sqrt/copy)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(p_hbm, g_hbm, m_hbm, v_hbm, lr, beta1, beta2, wd, bc1, bc2):";
    "    r_total = " ++ ms;
    "    c_total = " ++ ns;
    "    eps_val = float(" ++ en ++ ") / float(" ++ ed ++ ")";
    "    p_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    m_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    v_out = nl.ndarray((r_total, c_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_r = 128";
    "    tile_c = 512";
    "    p_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    g_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    m_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    v_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6144%Z ++ ")";
    "    g_sq_se = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8192%Z ++ ")";
    "    denom_se = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10240%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    r_tiles = (r_total + tile_r - 1) // tile_r";
    "    c_tiles = (c_total + tile_c - 1) // tile_c";
    "    decay = 1.0 - lr * wd";
    "    inv_bc1 = 1.0 / bc1";
    "    inv_bc2 = 1.0 / bc2";
    "    one_minus_b1 = 1.0 - beta1";
    "    one_minus_b2 = 1.0 - beta2";
    "    for ri in nl.affine_range(r_tiles):";
    "        r0 = ri * tile_r";
    "        r_cur = min(tile_r, r_total - r0)";
    "        for ci in nl.affine_range(c_tiles):";
    "            c0 = ci * tile_c";
    "            c_cur = min(tile_c, c_total - c0)";
    "            if r_cur < tile_r or c_cur < tile_c:";
    "                nisa.memset(p_sbuf, value=0.0)";
    "                nisa.memset(g_sbuf, value=0.0)";
    "                nisa.memset(m_sbuf, value=0.0)";
    "                nisa.memset(v_sbuf, value=0.0)";
    "                nisa.dma_copy(p_sbuf[0:r_cur, 0:c_cur], p_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(g_sbuf[0:r_cur, 0:c_cur], g_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(m_sbuf[0:r_cur, 0:c_cur], m_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "                nisa.dma_copy(v_sbuf[0:r_cur, 0:c_cur], v_hbm[r0:r0 + r_cur, c0:c0 + c_cur])";
    "            else:";
    "                nisa.dma_copy(p_sbuf, p_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(g_sbuf, g_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(m_sbuf, m_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "                nisa.dma_copy(v_sbuf, v_hbm[r0:r0 + tile_r, c0:c0 + tile_c])";
    "            nisa.activation(m_sbuf, op=nl.copy, data=m_sbuf, scale=beta1, engine=nisa.engine.scalar)";
    "            nisa.activation(g_sq_se, op=nl.copy, data=g_sbuf, scale=one_minus_b1, engine=nisa.engine.scalar)";
    "            nisa.tensor_tensor(m_sbuf, m_sbuf, g_sq_se, op=nl.add)";
    "            nisa.activation(g_sq_se, op=nl.square, data=g_sbuf, engine=nisa.engine.scalar)";
    "            nisa.activation(g_sq_se, op=nl.copy, data=g_sq_se, scale=one_minus_b2, engine=nisa.engine.scalar)";
    "            nisa.activation(v_sbuf, op=nl.copy, data=v_sbuf, scale=beta2, engine=nisa.engine.scalar)";
    "            nisa.tensor_tensor(v_sbuf, v_sbuf, g_sq_se, op=nl.add)";
    "            nisa.activation(denom_se, op=nl.sqrt, data=v_sbuf, scale=inv_bc2, engine=nisa.engine.scalar)";
    "            nisa.tensor_scalar(denom_se, denom_se, op0=nl.add, operand0=eps_val)";
    "            nisa.reciprocal(denom_se, denom_se)";
    "            nisa.activation(g_sq_se, op=nl.copy, data=m_sbuf, scale=lr * inv_bc1, engine=nisa.engine.scalar)";
    "            nisa.tensor_tensor(g_sq_se, g_sq_se, denom_se, op=nl.multiply)";
    "            nisa.activation(p_sbuf, op=nl.copy, data=p_sbuf, scale=decay, engine=nisa.engine.scalar)";
    "            nisa.tensor_tensor(p_sbuf, p_sbuf, g_sq_se, op=nl.subtract)"
  ] ++ store_lines ++ [
    "    return p_out, m_out, v_out"
  ]).

Definition emit_mamba_scan_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ds := trn_nat_s (tkc_m cfg) in
  let ls := trn_nat_s (tkc_n cfg) in
  let ns := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    out_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 20480%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "                nisa.tensor_copy(out_bf[0:d_cur, 0:l_cur], acc_sbuf[0:d_cur, 0:l_cur], engine=nisa.engine.vector)";
        "                nisa.dma_copy(out_hbm[d0:d0 + d_cur, l0:l0 + l_cur], out_bf[0:d_cur, 0:l_cur])" ]
    else
      [ "                nisa.dma_copy(out_hbm[d0:d0 + d_cur, l0:l0 + l_cur], acc_sbuf[0:d_cur, 0:l_cur])" ] in
  trn_lines (trn_header "trn.mamba_scan (Pass 7 0-PSUM 10-buffer selective scan)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(delta_hbm, u_hbm, a_hbm, b_hbm, c_hbm):";
    "    d_total = " ++ ds;
    "    l_total = " ++ ls;
    "    n_state = " ++ ns;
    "    out_hbm = nl.ndarray((d_total, l_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_d = 128";
    "    tile_l = 512";
    "    delta_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    u_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    b_row = nl.ndarray((1, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4160%Z ++ ")";
    "    b_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6208%Z ++ ")";
    "    c_row = nl.ndarray((1, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8256%Z ++ ")";
    "    c_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10304%Z ++ ")";
    "    dA_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12352%Z ++ ")";
    "    dBu_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14400%Z ++ ")";
    "    scan_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 16448%Z ++ ")";
    "    carry_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18496%Z ++ ")";
    "    acc_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18560%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    d_tiles = (d_total + tile_d - 1) // tile_d";
    "    l_tiles = (l_total + tile_l - 1) // tile_l";
    "    for di in nl.affine_range(d_tiles):";
    "        d0 = di * tile_d";
    "        d_cur = min(tile_d, d_total - d0)";
    "        for ni in nl.affine_range(n_state):";
    "            nisa.memset(a_sbuf, value=0.0)";
    "            nisa.dma_copy(a_sbuf[0:d_cur, 0:1], a_hbm[d0:d0 + d_cur, ni:ni + 1])";
    "            nisa.memset(carry_sbuf, value=0.0)";
    "            for li in nl.affine_range(l_tiles):";
    "                l0 = li * tile_l";
    "                l_cur = min(tile_l, l_total - l0)";
    "                nisa.memset(delta_sbuf, value=0.0)";
    "                nisa.memset(u_sbuf, value=0.0)";
    "                nisa.memset(b_row, value=0.0)";
    "                nisa.memset(c_row, value=0.0)";
    "                nisa.dma_copy(delta_sbuf[0:d_cur, 0:l_cur], delta_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                nisa.dma_copy(u_sbuf[0:d_cur, 0:l_cur], u_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                nisa.dma_copy(b_row[0:1, 0:l_cur], b_hbm[ni:ni + 1, l0:l0 + l_cur])";
    "                nisa.dma_copy(c_row[0:1, 0:l_cur], c_hbm[ni:ni + 1, l0:l0 + l_cur])";
    "                nisa.nc_stream_shuffle(dst=b_bcast[0:32, 0:512], src=b_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=b_bcast[32:64, 0:512], src=b_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=b_bcast[64:96, 0:512], src=b_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=b_bcast[96:128, 0:512], src=b_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=c_bcast[0:32, 0:512], src=c_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=c_bcast[32:64, 0:512], src=c_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=c_bcast[64:96, 0:512], src=c_row, shuffle_mask=[0] * 32)";
    "                nisa.nc_stream_shuffle(dst=c_bcast[96:128, 0:512], src=c_row, shuffle_mask=[0] * 32)";
    "                nisa.tensor_scalar(dA_sbuf, delta_sbuf, op0=nl.multiply, operand0=a_sbuf)";
    "                nisa.activation(dA_sbuf, op=nl.exp, data=dA_sbuf, engine=nisa.engine.scalar)";
    "                nisa.tensor_tensor(dBu_sbuf, delta_sbuf, b_bcast, op=nl.multiply)";
    "                nisa.tensor_tensor(dBu_sbuf, dBu_sbuf, u_sbuf, op=nl.multiply)";
    "                nisa.tensor_tensor_scan(dst=scan_sbuf, data0=dA_sbuf, data1=dBu_sbuf, initial=carry_sbuf, op0=nl.multiply, op1=nl.add)";
    "                nisa.tensor_copy(carry_sbuf, scan_sbuf[0:128, l_cur - 1:l_cur], engine=nisa.engine.vector)";
    "                nisa.tensor_tensor(scan_sbuf, scan_sbuf, c_bcast, op=nl.multiply)";
    "                if ni == 0:";
    "                    nisa.tensor_copy(acc_sbuf, scan_sbuf, engine=nisa.engine.vector)";
    "                else:";
    "                    nisa.memset(acc_sbuf, value=0.0)";
    "                    nisa.dma_copy(acc_sbuf[0:d_cur, 0:l_cur], out_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                    nisa.tensor_tensor(acc_sbuf, acc_sbuf, scan_sbuf, op=nl.add)"
  ] ++ store_lines ++ [
    "    return out_hbm"
  ]).

Definition emit_mamba_scan_v2_source (cfg : trn_kernel_config) : string :=
  let sbuf_addr := trn_sbuf_addr_suffix_z (tkc_sbuf_ssa_unpin cfg) in
  let sym := tkc_symbol cfg in
  let ds := trn_nat_s (tkc_m cfg) in
  let ls := trn_nat_s (tkc_n cfg) in
  let ns := trn_nat_s (tkc_k cfg) in
  let out_dt := trn_out_dtype_str cfg in
  let bf16_alloc :=
    if tkc_bf16_out cfg then
      [ "    out_bf = nl.ndarray((128, 512), dtype=nl.bfloat16, buffer=nl.sbuf" ++ sbuf_addr 20672%Z ++ ")" ]
    else [] in
  let store_lines :=
    if tkc_bf16_out cfg then
      [ "                nisa.tensor_copy(out_bf[0:d_cur, 0:l_cur], acc_sbuf[0:d_cur, 0:l_cur], engine=nisa.engine.vector)";
        "                nisa.dma_copy(out_hbm[d0:d0 + d_cur, l0:l0 + l_cur], out_bf[0:d_cur, 0:l_cur])" ]
    else
      [ "                nisa.dma_copy(out_hbm[d0:d0 + d_cur, l0:l0 + l_cur], acc_sbuf[0:d_cur, 0:l_cur])" ] in
  trn_lines (trn_header "trn.mamba_scan (Roofline V2 Pass V2-5: SE fused exp(scale=a) + partition-0 bulk nc_stream_shuffle)" ++ [
    "@nki.jit";
    "def " ++ sym ++ "(delta_hbm, u_hbm, a_hbm, b_hbm, c_hbm):";
    "    d_total = " ++ ds;
    "    l_total = " ++ ls;
    "    n_state = " ++ ns;
    "    out_hbm = nl.ndarray((d_total, l_total), dtype=" ++ out_dt ++ ", buffer=nl.shared_hbm)";
    "    tile_d = 128";
    "    tile_l = 512";
    "    s_blk = 16";
    "    delta_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 0%Z ++ ")";
    "    u_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 2048%Z ++ ")";
    "    a_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4096%Z ++ ")";
    "    b_bulk = nl.ndarray((16, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 4160%Z ++ ")";
    "    c_bulk = nl.ndarray((16, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 6208%Z ++ ")";
    "    b_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 8256%Z ++ ")";
    "    c_bcast = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 10304%Z ++ ")";
    "    dA_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 12352%Z ++ ")";
    "    dBu_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 14400%Z ++ ")";
    "    scan_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 16448%Z ++ ")";
    "    carry_all = nl.ndarray((128, 16), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18496%Z ++ ")";
    "    carry_sbuf = nl.ndarray((128, 1), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18560%Z ++ ")";
    "    acc_sbuf = nl.ndarray((128, 512), dtype=nl.float32, buffer=nl.sbuf" ++ sbuf_addr 18624%Z ++ ")"
  ] ++ bf16_alloc ++ [
    "    d_tiles = (d_total + tile_d - 1) // tile_d";
    "    l_tiles = (l_total + tile_l - 1) // tile_l";
    "    s_groups = (n_state + s_blk - 1) // s_blk";
    "    for di in nl.affine_range(d_tiles):";
    "        d0 = di * tile_d";
    "        d_cur = min(tile_d, d_total - d0)";
    "        for sg in nl.affine_range(s_groups):";
    "            s0 = sg * s_blk";
    "            s_cur = min(s_blk, n_state - s0)";
    "            nisa.memset(carry_all, value=0.0)";
    "            for li in nl.affine_range(l_tiles):";
    "                l0 = li * tile_l";
    "                l_cur = min(tile_l, l_total - l0)";
    "                nisa.memset(delta_sbuf, value=0.0)";
    "                nisa.memset(u_sbuf, value=0.0)";
    "                nisa.memset(b_bulk, value=0.0)";
    "                nisa.memset(c_bulk, value=0.0)";
    "                nisa.dma_copy(delta_sbuf[0:d_cur, 0:l_cur], delta_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                nisa.dma_copy(u_sbuf[0:d_cur, 0:l_cur], u_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                nisa.dma_copy(b_bulk[0:s_cur, 0:l_cur], b_hbm[s0:s0 + s_cur, l0:l0 + l_cur])";
    "                nisa.dma_copy(c_bulk[0:s_cur, 0:l_cur], c_hbm[s0:s0 + s_cur, l0:l0 + l_cur])";
    "                if sg == 0:";
    "                    nisa.memset(acc_sbuf, value=0.0)";
    "                else:";
    "                    nisa.memset(acc_sbuf, value=0.0)";
    "                    nisa.dma_copy(acc_sbuf[0:d_cur, 0:l_cur], out_hbm[d0:d0 + d_cur, l0:l0 + l_cur])";
    "                for ni_loc in nl.affine_range(s_cur):";
    "                    ni = s0 + ni_loc";
    "                    nisa.memset(a_sbuf, value=0.0)";
    "                    nisa.dma_copy(a_sbuf[0:d_cur, 0:1], a_hbm[d0:d0 + d_cur, ni:ni + 1])";
    "                    nisa.nc_stream_shuffle(dst=b_bcast[0:32, 0:512], src=b_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=b_bcast[32:64, 0:512], src=b_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=b_bcast[64:96, 0:512], src=b_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=b_bcast[96:128, 0:512], src=b_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=c_bcast[0:32, 0:512], src=c_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=c_bcast[32:64, 0:512], src=c_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=c_bcast[64:96, 0:512], src=c_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.nc_stream_shuffle(dst=c_bcast[96:128, 0:512], src=c_bulk, shuffle_mask=[ni_loc] * 32)";
    "                    nisa.activation(dA_sbuf, op=nl.exp, data=delta_sbuf, scale=a_sbuf, engine=nisa.engine.scalar)";
    "                    nisa.tensor_tensor(dBu_sbuf, delta_sbuf, b_bcast, op=nl.multiply)";
    "                    nisa.tensor_tensor(dBu_sbuf, dBu_sbuf, u_sbuf, op=nl.multiply)";
    "                    nisa.tensor_copy(carry_sbuf, carry_all[0:128, ni_loc:ni_loc + 1], engine=nisa.engine.vector)";
    "                    nisa.tensor_tensor_scan(dst=scan_sbuf, data0=dA_sbuf, data1=dBu_sbuf, initial=carry_sbuf, op0=nl.multiply, op1=nl.add)";
    "                    nisa.tensor_copy(carry_all[0:128, ni_loc:ni_loc + 1], scan_sbuf[0:128, l_cur - 1:l_cur], engine=nisa.engine.vector)";
    "                    nisa.tensor_tensor(scan_sbuf, scan_sbuf, c_bcast, op=nl.multiply)";
    "                    nisa.tensor_tensor(acc_sbuf, acc_sbuf, scan_sbuf, op=nl.add)"
  ] ++ store_lines ++ [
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
          | TrnKindAddRmsnormGemm =>
              if tkc_has_residual_add cfg then emit_add_rmsnorm_bf16_gemm_source cfg
              else emit_rmsnorm_matmul_source cfg
          | TrnKindBmmSoftmax =>
              if tkc_roofline_v2 cfg then emit_bmm_online_softmax_v2_source cfg
              else emit_bmm_online_softmax_source cfg
          | TrnKindTransposeMatmul => emit_transpose_matmul_source cfg
          | TrnKindBmm => emit_bmm_source cfg
          | TrnKindRmsnormMatmul => emit_rmsnorm_matmul_source cfg
          | TrnKindMatmulAddRmsnorm => emit_matmul_add_rmsnorm_source cfg
          | TrnKindSwiGlu =>
              if tkc_roofline_v2 cfg then emit_swiglu_v2_source cfg
              else emit_swiglu_source cfg
          | TrnKindLora => emit_lora_source cfg
          | TrnKindGqaCausalSdpa => emit_gqa_causal_sdpa_source cfg
          | TrnKindSilu => emit_silu_source cfg
          | TrnKindRope =>
              if tkc_roofline_v2 cfg then emit_rope_v2_source cfg
              else emit_rope_source cfg
          | TrnKindAdamW =>
              if tkc_roofline_v2 cfg then emit_adamw_v2_source cfg
              else emit_adamw_source cfg
          | TrnKindMambaScan =>
              if tkc_roofline_v2 cfg then emit_mamba_scan_v2_source cfg
              else emit_mamba_scan_source cfg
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
