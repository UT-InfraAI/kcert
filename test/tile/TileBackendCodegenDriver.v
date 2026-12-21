(** * End-to-End Rocq Driver for TileBackendCodegen Simulator & Validator Parity

    Constructs concrete [decoded_function] and [pipeline_program] [scf.for] ASTs
    across AWS Trainium ([trn1@v0], [trn2@v0]) and Google TPU ([tpu_v5e@v0],
    [tpu_v6e@v0]), binds them via [TileSourceBinders], compiles them through
    [TileBackendCodegen.compile_bound_tile_slice], verifies all negative
    controls in Rocq via [vm_compute], and serializes every positive compiled
    artifact as JSON for [test/tile/test_codegen_sim_parity.py]. *)
From Stdlib Require Import Lists.List Strings.String Strings.Ascii ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  NormalizedStructured NormalizedDeclarations PipelineProgram
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingConversions
  FloatingSoftware FloatingHardware FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Spec.target Require Import Baseline.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Baseline.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScalarDag TileSourceBinders.
From Kcert.Emit Require Import NormalizedPrinter TileBackendCodegen.
Import ListNotations.
Local Open Scope Z_scope.

(** ** 1. Concrete [scf.for] AST Builder Helpers *)

Definition d_memref (fmt : floating_format) (ext : Z) : runtime_type :=
  FloatingMemrefType fmt (rank_one_constraints (floating_format_storage fmt) ext).

Definition d_ret (xs : list structured_instruction) : structured_region :=
  fold_right RegionDo (RegionEnd ReturnExit []) xs.

Definition d_y0 (xs : list structured_instruction) : structured_region :=
  fold_right RegionDo (RegionEnd YieldExit []) xs.

Definition d_y1 (xs : list structured_instruction) (y : nat) : structured_region :=
  fold_right RegionDo (RegionEnd YieldExit [y]) xs.

Definition d_ld (id v idx : nat) : structured_instruction :=
  LoadInstruction id v [idx].

Definition d_st (v val idx : nat) : structured_instruction :=
  StoreInstruction v val [idx].

Definition d_for (lo hi st iv : nat) (body : structured_region) : structured_instruction :=
  ForInstruction lo hi st iv [] [] [] [] body.

Definition d_fold (lo hi st iv acc init res : nat) (body : structured_region)
    : structured_instruction :=
  ForInstruction lo hi st iv [acc] [init] [res] [FloatingType Binary32] body.

Definition d_ci (id : nat) (z : Z) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Constant z; scalar_operands := [];
       scalar_result := Index; scalar_properties := [] |} [].

Definition d_cf (id : nat) (raw : Z) : structured_instruction :=
  FloatingInstruction id (FloatConstant Binary32 raw) [].

Definition d_idx (id : nat) (op : binary_opcode) (a b : nat) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Binary op; scalar_operands := [Index; Index];
       scalar_result := Index; scalar_properties := [] |} [a; b].

Definition d_cmpi (id : nat) (pred : integer_predicate) (a b : nat) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |} [a; b].

Definition d_fp (id : nat) (op : floating_compute_binary_operation) (a b : nat)
    : structured_instruction :=
  FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a; b].

Definition d_fma (id a b c : nat) : structured_instruction :=
  FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c].

Definition d_sqrt (id a : nat) : structured_instruction :=
  FloatingInstruction id (FloatUnary Binary32 NearestEven ComputeSqrt) [a].

Definition d_exp (id a : nat) : structured_instruction :=
  FloatingInstruction id (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [a].

Definition d_tanh (id a : nat) : structured_instruction :=
  FloatingInstruction id (FloatHardwareUnary (HardwareFP32HopperUnary HopperFP32Tanh)) [a].

Definition d_cmpf (id : nat) (pred : floating_predicate) (a b : nat) : structured_instruction :=
  FloatingInstruction id (FloatCompare Binary32 pred) [a; b].

Definition d_sel (id k y n : nat) : structured_instruction :=
  FloatingInstruction id (FloatSelect Binary32) [k; y; n].

Definition d_extf (id : nat) (src : floating_format) (a : nat) : structured_instruction :=
  FloatingInstruction id (FloatConvert src Binary32 NearestEven false) [a].

Definition d_truncf (id : nat) (dst : floating_format) (a : nat) : structured_instruction :=
  FloatingInstruction id (FloatConvert Binary32 dst NearestEven false) [a].

Definition mk_fn (sym : string) (params : list (nat * runtime_type))
    (body : structured_region) : decoded_function :=
  {| decoded_function_symbol := sym;
     decoded_function_role := ReferenceFunction;
     decoded_function_parameters := params;
     decoded_function_returns := [];
     decoded_function_attributions := [];
     decoded_function_properties :=
       {| property_visibility := None; property_known_block := None; property_known_grid := None |};
     decoded_function_region :=
       {| decoded_argument_ids := map fst params;
          decoded_argument_types := map snd params;
          decoded_local_environment := fun _ => None;
          decoded_body := body |} |}.

Definition mk_buf_req (p : nat) (r w : bool) : buffer_requirement :=
  {| buffer_argument := p; buffer_alignment := 16;
     buffer_readable := r; buffer_writable := w; buffer_initialized := [] |}.

(** Useful FP32 bit patterns *)
Definition fp32_inv_128   : Z := 1006632960. (* 1/128 = 2^-7 *)
Definition fp32_inv_256   : Z := 998244352.  (* 1/256 = 2^-8 *)
Definition fp32_eps_1e6   : Z := 897988541.  (* ~1e-6 *)
Definition fp32_scale_8th : Z := 1040187392. (* 0.125 = 1/sqrt(64) *)
Definition fp32_alpha_05  : Z := 1056964608. (* 0.5 *)
Definition fp32_neg_2     : Z := 3221225472. (* -2.0 *)

(** Target shortcuts *)
Definition t_a100    : baseline_target := a100_default_target "a100"%string.
Definition t_h100    : baseline_target := h100_default_target "h100"%string.
Definition t_trn1    : baseline_target := trn1_default_target "trn1"%string.
Definition t_trn2    : baseline_target := trn2_default_target "trn2"%string.
Definition t_tpu_v5e : baseline_target := tpu_v5e_default_target "tpu_v5e"%string.
Definition t_tpu_v6e : baseline_target := tpu_v6e_default_target "tpu_v6e"%string.

(** Wrap a single [decoded_function] as a 1-stage [bound_pipeline_stage] *)
Fixpoint memref_param_pairs (pos : nat) (ps : list (nat * runtime_type)) : list (nat * nat) :=
  match ps with
  | [] => []
  | (pid, FloatingMemrefType _ _) :: rest => (pos, pid) :: memref_param_pairs (S pos) rest
  | _ :: rest => memref_param_pairs (S pos) rest
  end.

Definition bind_single (fn : decoded_function) : option (list bound_pipeline_stage) :=
  match bind_scf_stage fn with
  | Some bs =>
      let ab := memref_param_pairs 0%nat (decoded_function_parameters fn) in
      Some [{| bps_stage_index := 0%nat;
               bps_stage_id := decoded_function_symbol fn;
               bps_symbol := decoded_function_symbol fn;
               bps_bound := bs;
               bps_arg_bufs := ab;
               bps_read_bufs := stage_read_params bs;
               bps_write_bufs := stage_write_params bs;
               bps_incoming_edges := [] |}]
  | None => None
  end.

Definition compile_single (target : baseline_target) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (sym : string) (fn : decoded_function)
    : option compiled_tile_artifact :=
  match bind_single fn with
  | Some stages => compile_bound_tile_slice target pol sched sym stages []
  | None => None
  end.

Definition compile_pipe (target : baseline_target) (pol : tile_numerical_policy)
    (sched : tile_schedule_spec) (sym : string)
    (prog : pipeline_program) (fns : list decoded_function)
    (idxs : list nat) (live : list nat)
    : option compiled_tile_artifact :=
  match bind_scf_pipeline_slice prog fns idxs with
  | Some stages => compile_bound_tile_slice target pol sched sym stages live
  | None => None
  end.

(** ** 2. Parameterized [scf.for] Workload Builders *)

(** Standard GEMM: A[M,K] * B[K,N] -> C[M,N] with configurable formats *)
Definition mk_gemm_fn (sym : string) (m n k : Z)
    (lhs_fmt rhs_fmt out_fmt : floating_format) : decoded_function :=
  let ext_l := match lhs_fmt with Binary32 => [] | f => [d_extf 31 f 29] end in
  let l_v := match lhs_fmt with Binary32 => 29%nat | _ => 31%nat end in
  let ext_r := match rhs_fmt with Binary32 => [] | f => [d_extf 32 f 30] end in
  let r_v := match rhs_fmt with Binary32 => 30%nat | _ => 32%nat end in
  let post_o := match out_fmt with Binary32 => [] | f => [d_truncf 36 f 35] end in
  let o_v := match out_fmt with Binary32 => 35%nat | _ => 36%nat end in
  mk_fn sym
    [(0%nat, d_memref lhs_fmt (m * k));
     (1%nat, d_memref rhs_fmt (k * n));
     (2%nat, d_memref out_fmt (m * n))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 m; d_ci 13 n; d_ci 14 k;
      d_cf 15 fp32_pos_zero;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 14;
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 ([
          d_fold 10 14 11 24 25 15 35 (d_y1 ([
            d_idx 26 Add 21 24;
            d_idx 27 Mul 24 13;
            d_idx 28 Add 27 23;
            d_ld 29 0 26;
            d_ld 30 1 28
          ] ++ ext_l ++ ext_r ++ [
            d_fma 34 l_v r_v 25
          ]) 34)
        ] ++ post_o ++ [
          d_idx 37 Add 22 23;
          d_st 2 o_v 37
        ]))
      ])
    ]).

(** Transposed-LHS BF16 GEMM: A[K,M]^T * B[K,N] -> C[M,N] *)
Definition mk_gemm_t_lhs_fn (sym : string) (m n k : Z) : decoded_function :=
  mk_fn sym
    [(0%nat, d_memref BFloat16 (k * m));
     (1%nat, d_memref BFloat16 (k * n));
     (2%nat, d_memref Binary32 (m * n))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 m; d_ci 13 n; d_ci 14 k;
      d_cf 15 fp32_pos_zero;
      d_for 10 12 11 20 (d_y0 [
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 [
          d_fold 10 14 11 24 25 15 35 (d_y1 [
            d_idx 26 Mul 24 12;
            d_idx 27 Add 26 20;
            d_idx 28 Mul 24 13;
            d_idx 29 Add 28 23;
            d_ld 30 0 27;
            d_ld 31 1 29;
            d_extf 32 BFloat16 30;
            d_extf 33 BFloat16 31;
            d_fma 34 32 33 25
          ] 34);
          d_idx 36 Add 22 23;
          d_st 2 35 36
        ])
      ])
    ]).

(** Batched GEMM: A[B,M,K] * B[B,K,N] -> C[B,M,N] *)
Definition mk_bmm_fn (sym : string) (bsz m n k : Z) : decoded_function :=
  mk_fn sym
    [(0%nat, d_memref BFloat16 (bsz * m * k));
     (1%nat, d_memref BFloat16 (bsz * k * n));
     (2%nat, d_memref Binary32 (bsz * m * n))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 bsz; d_ci 13 m; d_ci 14 n; d_ci 15 k;
      d_ci 16 (m * k); d_ci 17 (k * n); d_ci 18 (m * n);
      d_cf 19 fp32_pos_zero;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 16;
        d_idx 22 Mul 20 17;
        d_idx 23 Mul 20 18;
        d_for 10 13 11 24 (d_y0 [
          d_idx 25 Mul 24 15;
          d_idx 26 Add 21 25;
          d_idx 27 Mul 24 14;
          d_idx 28 Add 23 27;
          d_for 10 14 11 29 (d_y0 [
            d_fold 10 15 11 30 31 19 40 (d_y1 [
              d_idx 32 Add 26 30;
              d_idx 33 Mul 30 14;
              d_idx 34 Add 33 29;
              d_idx 35 Add 22 34;
              d_ld 36 0 32;
              d_ld 37 1 35;
              d_extf 38 BFloat16 36;
              d_extf 39 BFloat16 37;
              d_fma 42 38 39 31
            ] 42);
            d_idx 41 Add 28 29;
            d_st 2 40 41
          ])
        ])
      ])
    ]).

(** RMSNorm: y[r,c] = x[r,c] * rsqrt(mean(x[r,:]^2) + eps) * w[c] *)
Definition mk_rmsnorm_fn (sym : string) (m n inv_n_bits : Z) : decoded_function :=
  mk_fn sym
    [(0%nat, d_memref Binary32 (m * n));
     (1%nat, d_memref Binary32 n);
     (2%nat, d_memref Binary32 (m * n))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 m; d_ci 13 n;
      d_cf 14 fp32_pos_zero; d_cf 15 fp32_pos_one; d_cf 16 inv_n_bits; d_cf 17 fp32_eps_1e6;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 13;
        d_fold 10 13 11 22 23 14 28 (d_y1 [
          d_idx 24 Add 21 22;
          d_ld 25 0 24;
          d_fp 26 ComputeMultiply 25 25;
          d_fp 27 ComputeAdd 23 26
        ] 27);
        d_fp 29 ComputeMultiply 28 16;
        d_fp 30 ComputeAdd 29 17;
        d_sqrt 31 30;
        d_fp 32 ComputeDivide 15 31;
        d_for 10 13 11 33 (d_y0 [
          d_idx 34 Add 21 33;
          d_ld 35 0 34;
          d_ld 36 1 33;
          d_fp 37 ComputeMultiply 35 32;
          d_fp 38 ComputeMultiply 37 36;
          d_st 2 38 34
        ])
      ])
    ]).

(** Softmax: 2-pass row softmax over [M, N] *)
Definition mk_softmax_fn (sym : string) (m n : Z) : decoded_function :=
  mk_fn sym
    [(0%nat, d_memref Binary32 (m * n));
     (1%nat, d_memref Binary32 (m * n))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 m; d_ci 13 n;
      d_cf 14 fp32_pos_zero;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 13;
        d_ld 22 0 21;
        d_fold 10 13 11 23 24 22 29 (d_y1 [
          d_idx 25 Add 21 23;
          d_ld 26 0 25;
          d_cmpf 27 FloatOrderedGreater 26 24;
          d_sel 28 27 26 24
        ] 28);
        d_fold 10 13 11 30 31 14 37 (d_y1 [
          d_idx 32 Add 21 30;
          d_ld 33 0 32;
          d_fp 34 ComputeSubtract 33 29;
          d_exp 35 34;
          d_fp 36 ComputeAdd 31 35
        ] 36);
        d_for 10 13 11 38 (d_y0 [
          d_idx 39 Add 21 38;
          d_ld 40 0 39;
          d_fp 41 ComputeSubtract 40 29;
          d_exp 42 41;
          d_fp 43 ComputeDivide 42 37;
          d_st 1 43 39
        ])
      ])
    ]).

(** SiLU 1D elementwise: x / (1 + exp(-x)) -> UnarySilu *)
Definition fn_silu_1d : decoded_function :=
  mk_fn "silu_1d"%string
    [(0%nat, d_memref Binary32 512);
     (1%nat, d_memref Binary32 512)]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 512;
      d_cf 13 fp32_pos_zero; d_cf 14 fp32_pos_one;
      d_for 10 12 11 20 (d_y0 [
        d_ld 21 0 20;
        d_fp 22 ComputeSubtract 13 21;
        d_exp 23 22;
        d_fp 24 ComputeAdd 14 23;
        d_fp 25 ComputeDivide 21 24;
        d_st 1 25 20
      ])
    ]).

(** Split-half RoPE: M=64, H=32, D=64 *)
Definition fn_rope_2d : decoded_function :=
  mk_fn "rope_2d"%string
    [(0%nat, d_memref Binary32 (64 * 64));
     (1%nat, d_memref Binary32 (64 * 32));
     (2%nat, d_memref Binary32 (64 * 32));
     (3%nat, d_memref Binary32 (64 * 64))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 64; d_ci 13 32;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 12;
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 [
          d_idx 24 Add 21 23;
          d_idx 25 Add 24 13;
          d_idx 26 Add 22 23;
          d_ld 27 0 24;
          d_ld 28 0 25;
          d_ld 29 1 26;
          d_ld 30 2 26;
          d_fp 31 ComputeMultiply 27 29;
          d_fp 32 ComputeMultiply 28 30;
          d_fp 33 ComputeSubtract 31 32;
          d_fp 34 ComputeMultiply 27 30;
          d_fp 35 ComputeMultiply 28 29;
          d_fp 36 ComputeAdd 34 35;
          d_st 3 33 24;
          d_st 3 36 25
        ])
      ])
    ]).

(** 3-output AdamW: M=64, N=128 *)
Definition fn_adamw_3out : decoded_function :=
  mk_fn "adamw_3out"%string
    [(0%nat, d_memref Binary32 (64 * 128));
     (1%nat, d_memref Binary32 (64 * 128));
     (2%nat, d_memref Binary32 (64 * 128));
     (3%nat, d_memref Binary32 (64 * 128));
     (4%nat, d_memref Binary32 (64 * 128));
     (5%nat, d_memref Binary32 (64 * 128));
     (6%nat, d_memref Binary32 (64 * 128));
     (7%nat, FloatingType Binary32);
     (8%nat, FloatingType Binary32);
     (9%nat, FloatingType Binary32)]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 64; d_ci 13 128;
      d_cf 14 fp32_pos_one; d_cf 15 fp32_eps_1e6;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 13;
        d_for 10 13 11 22 (d_y0 [
          d_idx 23 Add 21 22;
          d_ld 24 0 23;
          d_ld 25 1 23;
          d_ld 26 2 23;
          d_ld 27 3 23;
          d_fp 28 ComputeSubtract 14 8;
          d_fp 29 ComputeMultiply 8 26;
          d_fp 30 ComputeMultiply 28 25;
          d_fp 31 ComputeAdd 29 30;
          d_fp 32 ComputeSubtract 14 9;
          d_fp 33 ComputeMultiply 25 25;
          d_fp 34 ComputeMultiply 9 27;
          d_fp 35 ComputeMultiply 32 33;
          d_fp 36 ComputeAdd 34 35;
          d_fp 37 ComputeAdd 36 15;
          d_sqrt 38 37;
          d_fp 39 ComputeDivide 31 38;
          d_fp 40 ComputeMultiply 7 39;
          d_fp 41 ComputeSubtract 24 40;
          d_st 4 41 23;
          d_st 5 31 23;
          d_st 6 36 23
        ])
      ])
    ]).

(** Mamba affine scan: D=32, S=4, L=128, dA = exp(-2.0 * (delta * A)) -> UnaryExpScaled! *)
Definition fn_mamba_scan : decoded_function :=
  mk_fn "mamba_scan"%string
    [(0%nat, d_memref Binary32 (32 * 128)); (* delta *)
     (1%nat, d_memref Binary32 (32 * 128)); (* u *)
     (2%nat, d_memref Binary32 (32 * 4));   (* A *)
     (3%nat, d_memref Binary32 (4 * 128));  (* B *)
     (4%nat, d_memref Binary32 (4 * 128));  (* C *)
     (5%nat, d_memref Binary32 (32 * 128))] (* y *)
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 32; d_ci 13 4; d_ci 14 128;
      d_cf 15 fp32_pos_zero; d_cf 16 fp32_neg_2;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 14;
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 [
          d_idx 24 Add 22 23;
          d_idx 25 Mul 23 14;
          d_ld 26 2 24;
          d_fold 10 14 11 27 28 15 45 (d_y1 [
            d_idx 29 Add 21 27;
            d_idx 30 Add 25 27;
            d_ld 31 0 29;
            d_ld 32 1 29;
            d_ld 33 3 30;
            d_ld 34 4 30;
            d_fp 35 ComputeMultiply 31 26;
            d_fp 44 ComputeMultiply 35 16; (* -2.0 * (delta * A) -> UnaryExpScaled *)
            d_exp 36 44;
            d_fp 37 ComputeMultiply 31 33;
            d_fp 38 ComputeMultiply 37 32;
            d_fp 39 ComputeMultiply 36 28;
            d_fp 40 ComputeAdd 39 38;
            d_ld 41 5 29;
            d_fp 42 ComputeMultiply 40 34;
            d_fp 43 ComputeAdd 41 42;
            d_st 5 43 29
          ] 40)
        ])
      ])
    ]).

(** Unseen generic elementwise DAG: y[r,c] = tanh(0.5 * x[r,c] + b[r,c]) *)
Definition fn_unseen_axpy_tanh : decoded_function :=
  mk_fn "axpy_tanh"%string
    [(0%nat, d_memref Binary32 (64 * 128));
     (1%nat, d_memref Binary32 (64 * 128));
     (2%nat, d_memref Binary32 (64 * 128))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 64; d_ci 13 128;
      d_cf 14 fp32_alpha_05;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 13;
        d_for 10 13 11 22 (d_y0 [
          d_idx 23 Add 21 22;
          d_ld 24 0 23;
          d_ld 25 1 23;
          d_fp 26 ComputeMultiply 24 14;
          d_fp 27 ComputeAdd 26 25;
          d_tanh 28 27;
          d_st 2 28 23
        ])
      ])
    ]).

(** Exact-policy elementwise DAG: y[r,c] = x[r,c] * w[r,c] + b[r,c] (ZERO LUT/approx!) *)
Definition fn_exact_mul_add : decoded_function :=
  mk_fn "exact_mul_add"%string
    [(0%nat, d_memref Binary32 (64 * 128));
     (1%nat, d_memref Binary32 (64 * 128));
     (2%nat, d_memref Binary32 (64 * 128));
     (3%nat, d_memref Binary32 (64 * 128))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 64; d_ci 13 128;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 13;
        d_for 10 13 11 22 (d_y0 [
          d_idx 23 Add 21 22;
          d_ld 24 0 23;
          d_ld 25 1 23;
          d_ld 26 2 23;
          d_fp 27 ComputeMultiply 24 25;
          d_fp 28 ComputeAdd 27 26;
          d_st 3 28 23
        ])
      ])
    ]).

(** Unseen generic GEMM with post-contraction ScalarEpilogue: C[i,j] = max(0, dot + bias[j]) *)
Definition fn_unseen_gemm_bias_relu : decoded_function :=
  mk_fn "gemm_bias_relu"%string
    [(0%nat, d_memref BFloat16 (64 * 64));
     (1%nat, d_memref BFloat16 (64 * 128));
     (2%nat, d_memref Binary32 128);
     (3%nat, d_memref Binary32 (64 * 128))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 64; d_ci 13 128; d_ci 14 64;
      d_cf 15 fp32_pos_zero;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 14;
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 [
          d_fold 10 14 11 24 25 15 35 (d_y1 [
            d_idx 26 Add 21 24;
            d_idx 27 Mul 24 13;
            d_idx 28 Add 27 23;
            d_ld 29 0 26;
            d_ld 30 1 28;
            d_extf 31 BFloat16 29;
            d_extf 32 BFloat16 30;
            d_fma 34 31 32 25
          ] 34);
          d_ld 36 2 23;             (* bias[j] *)
          d_fp 37 ComputeAdd 35 36; (* dot + bias[j] *)
          d_cmpf 38 FloatOrderedGreater 37 15;
          d_sel 39 38 37 15;        (* max(dot + bias[j], 0.0) *)
          d_idx 40 Add 22 23;
          d_st 3 39 40
        ])
      ])
    ]).

(** ** 3. Multi-Stage Fused Pipeline Workloads *)

Definition mk_add_1d_fn (sym : string) (n : Z) : decoded_function :=
  mk_fn sym
    [(0%nat, d_memref Binary32 n);
     (1%nat, d_memref Binary32 n);
     (2%nat, d_memref Binary32 n)]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 n;
      d_for 10 12 11 20 (d_y0 [
        d_ld 21 0 20;
        d_ld 22 1 20;
        d_fp 23 ComputeAdd 21 22;
        d_st 2 23 20
      ])
    ]).

(** 3a. Fused [add; rmsnorm; gemm] (M=64, K=128, N=64) *)
Definition prog_add_rms_gemm : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 (64 * 128);
       PublicBuffer 1%nat Store32 (64 * 128);
       PublicBuffer 2%nat Store32 128;
       PublicBuffer 3%nat Store32 (128 * 64);
       PublicBuffer 4%nat Store32 (64 * 64);
       InternalAlloc 0%nat Store32 (64 * 128);
       InternalAlloc 1%nat Store32 (64 * 128)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat true false;
       mk_buf_req 4%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 4%nat); (1%nat, 4%nat); (2%nat, 4%nat); (3%nat, 4%nat)];
     pp_stages := [
       {| psc_id := "s_add"%string; psc_symbol := "s_add"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_rms"%string; psc_symbol := "s_rms"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 2%nat; StageBufferArg 6%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_gemm"%string; psc_symbol := "s_gemm"%string;
          psc_args := [StageBufferArg 6%nat; StageBufferArg 3%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_add_rms_gemm : list decoded_function :=
  [mk_add_1d_fn "s_add"%string (64 * 128);
   mk_rmsnorm_fn "s_rms"%string 64 128 fp32_inv_128;
   mk_gemm_fn "s_gemm"%string 64 64 128 Binary32 Binary32 Binary32].

(** 3b. Fused [gemm; add; rmsnorm] (M=64, K=64, N=128) *)
Definition prog_gemm_add_rms : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (64 * 64);   (* A *)
       PublicBuffer 1%nat Store16 (64 * 128);  (* B *)
       PublicBuffer 2%nat Store32 (64 * 128);  (* residual *)
       PublicBuffer 3%nat Store32 128;         (* w *)
       PublicBuffer 4%nat Store32 (64 * 128);  (* out *)
       InternalAlloc 0%nat Store32 (64 * 128); (* t_mm *)
       InternalAlloc 1%nat Store32 (64 * 128)  (* t_add *)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat true false;
       mk_buf_req 4%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 4%nat); (1%nat, 4%nat); (2%nat, 4%nat); (3%nat, 4%nat)];
     pp_stages := [
       {| psc_id := "s_gemm"%string; psc_symbol := "s_gemm"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_add"%string; psc_symbol := "s_add"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 2%nat; StageBufferArg 6%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_rms"%string; psc_symbol := "s_rms"%string;
          psc_args := [StageBufferArg 6%nat; StageBufferArg 3%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_gemm_add_rms : list decoded_function :=
  [mk_gemm_fn "s_gemm"%string 64 128 64 BFloat16 BFloat16 Binary32;
   mk_add_1d_fn "s_add"%string (64 * 128);
   mk_rmsnorm_fn "s_rms"%string 64 128 fp32_inv_128].

(** 3c. Fused [bmm; softmax] (B=2, M=64, N=64, K=32) *)
Definition prog_bmm_softmax : pipeline_program :=
  {| pp_public_arity := 3%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (2 * 64 * 32);
       PublicBuffer 1%nat Store16 (2 * 32 * 64);
       PublicBuffer 2%nat Store32 (2 * 64 * 64);
       InternalAlloc 0%nat Store32 (2 * 64 * 64)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false; mk_buf_req 2%nat false true
     ];
     pp_scalars := []; pp_separations := [];
     pp_stages := [
       {| psc_id := "s_bmm"%string; psc_symbol := "s_bmm"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 3%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_sm"%string; psc_symbol := "s_sm"%string;
          psc_args := [StageBufferArg 3%nat; StageBufferArg 2%nat];
          psc_reads := [0%nat]; psc_writes := [1%nat] |}
     ] |}.

Definition fns_bmm_softmax : list decoded_function :=
  [mk_bmm_fn "s_bmm"%string 2 64 64 32;
   mk_softmax_fn "s_sm"%string (2 * 64) 64].

(** 3d. Fused SwiGLU [gate; up; silu_mul; down] (M=64, K=64, H=128, D=64) *)
Definition fn_silu_mul_1d (n : Z) : decoded_function :=
  mk_fn "s_silu_mul"%string
    [(0%nat, d_memref Binary32 n);
     (1%nat, d_memref Binary32 n);
     (2%nat, d_memref Binary32 n)]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 n;
      d_cf 13 fp32_pos_zero; d_cf 14 fp32_pos_one;
      d_for 10 12 11 20 (d_y0 [
        d_ld 21 0 20; (* gate *)
        d_ld 22 1 20; (* up *)
        d_fp 23 ComputeSubtract 13 21;
        d_exp 24 23;
        d_fp 25 ComputeAdd 14 24;
        d_fp 26 ComputeDivide 21 25; (* silu(gate) *)
        d_fp 27 ComputeMultiply 26 22;
        d_st 2 27 20
      ])
    ]).

Definition prog_swiglu : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (64 * 64);    (* X *)
       PublicBuffer 1%nat Store16 (64 * 128);   (* W_gate *)
       PublicBuffer 2%nat Store16 (64 * 128);   (* W_up *)
       PublicBuffer 3%nat Store16 (128 * 64);   (* W_down *)
       PublicBuffer 4%nat Store32 (64 * 64);    (* out *)
       InternalAlloc 0%nat Store32 (64 * 128);  (* t_gate *)
       InternalAlloc 1%nat Store32 (64 * 128);  (* t_up *)
       InternalAlloc 2%nat Store32 (64 * 128)   (* t_act *)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat true false;
       mk_buf_req 4%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 4%nat); (1%nat, 4%nat); (2%nat, 4%nat); (3%nat, 4%nat)];
     pp_stages := [
       {| psc_id := "s_gate"%string; psc_symbol := "s_gate"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_up"%string; psc_symbol := "s_up"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 2%nat; StageBufferArg 6%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_silu_mul"%string; psc_symbol := "s_silu_mul"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 6%nat; StageBufferArg 7%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_down"%string; psc_symbol := "s_down"%string;
          psc_args := [StageBufferArg 7%nat; StageBufferArg 3%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_swiglu : list decoded_function :=
  [mk_gemm_fn "s_gate"%string 64 128 64 BFloat16 BFloat16 Binary32;
   mk_gemm_fn "s_up"%string   64 128 64 BFloat16 BFloat16 Binary32;
   fn_silu_mul_1d (64 * 128);
   mk_gemm_fn "s_down"%string 64 64 128 Binary32 BFloat16 Binary32].

(** 3e. Fused LoRA [base_gemm; lora_a; lora_b; add] (M=64, K=64, R=32, N=64) *)
Definition prog_lora : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (64 * 64);  (* X *)
       PublicBuffer 1%nat Store16 (64 * 64);  (* W *)
       PublicBuffer 2%nat Store16 (64 * 32);  (* A *)
       PublicBuffer 3%nat Store16 (32 * 64);  (* B *)
       PublicBuffer 4%nat Store32 (64 * 64);  (* out *)
       InternalAlloc 0%nat Store32 (64 * 64); (* t_base *)
       InternalAlloc 1%nat Store32 (64 * 32); (* t_h *)
       InternalAlloc 2%nat Store32 (64 * 64)  (* t_lora *)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat true false;
       mk_buf_req 4%nat false true
     ];
     pp_scalars := []; pp_separations := [];
     pp_stages := [
       {| psc_id := "s_base"%string; psc_symbol := "s_base"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_la"%string; psc_symbol := "s_la"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 2%nat; StageBufferArg 6%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_lb"%string; psc_symbol := "s_lb"%string;
          psc_args := [StageBufferArg 6%nat; StageBufferArg 3%nat; StageBufferArg 7%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_add"%string; psc_symbol := "s_add"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 7%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_lora : list decoded_function :=
  [mk_gemm_fn "s_base"%string 64 64 64 BFloat16 BFloat16 Binary32;
   mk_gemm_fn "s_la"%string   64 32 64 BFloat16 BFloat16 Binary32;
   mk_gemm_fn "s_lb"%string   64 64 32 Binary32 BFloat16 Binary32;
   mk_add_1d_fn "s_add"%string (64 * 64)].

(** 3f. Fused GQA Causal SDPA (Trainium): B=1, NQH=4, NKVH=2, G=2, M=64, N=128, D=64 *)
Definition fn_gqa_qk_causal : decoded_function :=
  mk_fn "s_qk"%string
    [(0%nat, d_memref BFloat16 (4 * 64 * 64));
     (1%nat, d_memref BFloat16 (2 * 128 * 64));
     (2%nat, d_memref Binary32 (4 * 64 * 128))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 4; d_ci 13 64; d_ci 14 128; d_ci 15 64; d_ci 16 2;
      d_ci 17 (64 * 64); d_ci 18 (128 * 64); d_ci 19 (64 * 128);
      d_cf 20 fp32_pos_zero; d_cf 21 fp32_scale_8th; d_cf 22 fp32_neg_inf;
      d_for 10 12 11 30 (d_y0 [ (* qh < 4 *)
        d_idx 31 DivU 30 16;    (* kvh = qh / 2 *)
        d_idx 32 Mul 30 17;     (* qh * (64*64) *)
        d_idx 33 Mul 31 18;     (* kvh * (128*64) *)
        d_idx 34 Mul 30 19;     (* qh * (64*128) *)
        d_for 10 13 11 35 (d_y0 [ (* r < 64 *)
          d_idx 36 Mul 35 15;
          d_idx 37 Add 32 36;
          d_idx 38 Mul 35 14;
          d_idx 39 Add 34 38;
          d_for 10 14 11 40 (d_y0 [ (* c < 128 *)
            d_idx 41 Mul 40 15;
            d_idx 42 Add 33 41;
            d_fold 10 15 11 43 44 20 50 (d_y1 [
              d_idx 45 Add 37 43;
              d_idx 46 Add 42 43;
              d_ld 47 0 45;
              d_ld 48 1 46;
              d_extf 49 BFloat16 47;
              d_extf 51 BFloat16 48;
              d_fma 52 49 51 44
            ] 52);
            d_fp 53 ComputeMultiply 50 21;
            d_cmpi 54 ULe 40 35; (* c <= r *)
            d_sel 55 54 53 22;
            d_idx 56 Add 39 40;
            d_st 2 55 56
          ])
        ])
      ])
    ]).

Definition fn_gqa_pv : decoded_function :=
  mk_fn "s_pv"%string
    [(0%nat, d_memref Binary32 (4 * 64 * 128));
     (1%nat, d_memref BFloat16 (2 * 128 * 64));
     (2%nat, d_memref Binary32 (4 * 64 * 64))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 4; d_ci 13 64; d_ci 14 64; d_ci 15 128; d_ci 16 2;
      d_ci 17 (64 * 128); d_ci 18 (128 * 64); d_ci 19 (64 * 64);
      d_cf 20 fp32_pos_zero;
      d_for 10 12 11 30 (d_y0 [ (* qh < 4 *)
        d_idx 31 DivU 30 16;
        d_idx 32 Mul 30 17;
        d_idx 33 Mul 31 18;
        d_idx 34 Mul 30 19;
        d_for 10 13 11 35 (d_y0 [ (* r < 64 *)
          d_idx 36 Mul 35 15;
          d_idx 37 Add 32 36;
          d_idx 38 Mul 35 14;
          d_idx 39 Add 34 38;
          d_for 10 14 11 40 (d_y0 [ (* d < 64 *)
            d_fold 10 15 11 41 42 20 50 (d_y1 [
              d_idx 43 Add 37 41;
              d_idx 44 Mul 41 14;
              d_idx 45 Add 44 40;
              d_idx 46 Add 33 45;
              d_ld 47 0 43;
              d_ld 48 1 46;
              d_extf 49 BFloat16 48;
              d_fma 51 47 49 42
            ] 51);
            d_idx 52 Add 39 40;
            d_st 2 50 52
          ])
        ])
      ])
    ]).

Definition prog_gqa_causal_sdpa : pipeline_program :=
  {| pp_public_arity := 4%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (4 * 64 * 64);   (* Q *)
       PublicBuffer 1%nat Store16 (2 * 128 * 64);  (* K *)
       PublicBuffer 2%nat Store16 (2 * 128 * 64);  (* V *)
       PublicBuffer 3%nat Store32 (4 * 64 * 64);   (* O *)
       InternalAlloc 0%nat Store32 (4 * 64 * 128); (* S *)
       InternalAlloc 1%nat Store32 (4 * 64 * 128)  (* P *)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 3%nat); (1%nat, 3%nat); (2%nat, 3%nat)];
     pp_stages := [
       {| psc_id := "s_qk"%string; psc_symbol := "s_qk"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_sm"%string; psc_symbol := "s_sm"%string;
          psc_args := [StageBufferArg 4%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat]; psc_writes := [1%nat] |};
       {| psc_id := "s_pv"%string; psc_symbol := "s_pv"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_gqa_causal_sdpa : list decoded_function :=
  [fn_gqa_qk_causal;
   mk_softmax_fn "s_sm"%string (4 * 64) 128;
   fn_gqa_pv].

(** 3g. Fused Online SDPA (TPU 2D): Q[128,64], K[128,64]^T, V[128,64] -> O[128,64] *)
Definition fn_tpu_qk_2d : decoded_function :=
  mk_fn "s_qk2d"%string
    [(0%nat, d_memref BFloat16 (128 * 64));
     (1%nat, d_memref BFloat16 (128 * 64));
     (2%nat, d_memref Binary32 (128 * 128))]
    (d_ret [
      d_ci 10 0; d_ci 11 1; d_ci 12 128; d_ci 13 128; d_ci 14 64;
      d_cf 15 fp32_pos_zero; d_cf 16 fp32_scale_8th;
      d_for 10 12 11 20 (d_y0 [
        d_idx 21 Mul 20 14;
        d_idx 22 Mul 20 13;
        d_for 10 13 11 23 (d_y0 [
          d_idx 24 Mul 23 14;
          d_fold 10 14 11 25 26 15 35 (d_y1 [
            d_idx 27 Add 21 25;
            d_idx 28 Add 24 25;
            d_ld 29 0 27;
            d_ld 30 1 28;
            d_extf 31 BFloat16 29;
            d_extf 32 BFloat16 30;
            d_fma 34 31 32 26
          ] 34);
          d_fp 36 ComputeMultiply 35 16;
          d_idx 37 Add 22 23;
          d_st 2 36 37
        ])
      ])
    ]).

Definition prog_tpu_sdpa : pipeline_program :=
  {| pp_public_arity := 4%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store16 (128 * 64);
       PublicBuffer 1%nat Store16 (128 * 64);
       PublicBuffer 2%nat Store16 (128 * 64);
       PublicBuffer 3%nat Store32 (128 * 64);
       InternalAlloc 0%nat Store32 (128 * 128);
       InternalAlloc 1%nat Store32 (128 * 128)
     ];
     pp_public_buffers := [
       mk_buf_req 0%nat true false; mk_buf_req 1%nat true false;
       mk_buf_req 2%nat true false; mk_buf_req 3%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 3%nat); (1%nat, 3%nat); (2%nat, 3%nat)];
     pp_stages := [
       {| psc_id := "s_qk2d"%string; psc_symbol := "s_qk2d"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_sm2d"%string; psc_symbol := "s_sm2d"%string;
          psc_args := [StageBufferArg 4%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat]; psc_writes := [1%nat] |};
       {| psc_id := "s_pv2d"%string; psc_symbol := "s_pv2d"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 2%nat; StageBufferArg 3%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Definition fns_tpu_sdpa : list decoded_function :=
  [fn_tpu_qk_2d;
   mk_softmax_fn "s_sm2d"%string 128 128;
   mk_gemm_fn "s_pv2d"%string 128 64 128 Binary32 BFloat16 Binary32].

(** ** 4. Schedules *)

Definition sched_default : tile_schedule_spec := default_tile_schedule_spec.

Definition sched_superblock_2x2 : tile_schedule_spec :=
  {| tss_superblock_m := 2%nat; tss_superblock_n := 2%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_dual_engine : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := Some 64%Z;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_ssa_unpin : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := true |}.

Definition sched_lnc2 : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := true;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_fp8_dr : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := true; tss_sbuf_ssa_unpin := false |}.

Definition sched_pack128 : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := true;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_se_offload : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := true; tss_pack_128 := false;
     tss_fuse_exp_scale := false; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_fuse_exp : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat; tss_superblock_n := 1%nat;
     tss_double_buffer := true; tss_psum_banks := 8%nat;
     tss_hoist_readonly := false; tss_dual_engine_split := None;
     tss_offload_ve_to_se := false; tss_pack_128 := false;
     tss_fuse_exp_scale := true; tss_spmd_lnc2 := false;
     tss_fp8_double_row := false; tss_sbuf_ssa_unpin := false |}.

Definition sched_tpu_v6e : tile_schedule_spec := default_tile_schedule_spec.

(** ** 5. Rocq-Verified Negative Controls (Fail-Closed Proofs via [vm_compute]) *)

Example neg_cuda_a100_rejected :
  compile_single t_a100 TilePolicyBounded sched_default "gemm"%string
    (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_cuda_h100_rejected :
  compile_single t_h100 TilePolicyBounded sched_default "gemm"%string
    (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_exact_rejects_trn_gemm :
  compile_single t_trn1 TilePolicyExact sched_default "gemm"%string
    (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_exact_rejects_tpu_gemm :
  compile_single t_tpu_v5e TilePolicyExact sched_default "gemm"%string
    (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_exact_rejects_trn_lut :
  compile_single t_trn1 TilePolicyExact sched_default "axpy_tanh"%string
    fn_unseen_axpy_tanh = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_exact_rejects_tpu_lut :
  compile_single t_tpu_v5e TilePolicyExact sched_default "axpy_tanh"%string
    fn_unseen_axpy_tanh = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_live_intermediate_rejected :
  compile_pipe t_trn1 TilePolicyBounded sched_default "fused_arg"%string
    prog_add_rms_gemm fns_add_rms_gemm [0%nat; 1%nat; 2%nat] [5%nat] = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_trn2_lnc2_rejected_on_trn1 :
  compile_single t_trn1 TilePolicyBounded sched_lnc2 "gemm_lnc2"%string
    (mk_gemm_fn "gemm_lnc2"%string 256 128 128 BFloat16 BFloat16 Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

Example neg_trn2_fp8_rejected_on_trn1 :
  compile_single t_trn1 TilePolicyBounded sched_fp8_dr "gemm_fp8"%string
    (mk_gemm_fn "gemm_fp8"%string 128 128 256 Float8E4M3FN Float8E4M3FN Binary32) = None.
Proof. vm_compute; reflexivity. Qed.

(** ** 6. Positive Parity Case Catalog *)

Definition parity_cases : list (string * option compiled_tile_artifact) := [
  (* Trainium single-stage & schedule passes *)
  ("trn1_gemm_aligned"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_gemm_aligned"%string
     (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32));
  ("trn1_gemm_ragged"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_gemm_ragged"%string
     (mk_gemm_fn "gemm"%string 96 100 80 BFloat16 BFloat16 Binary32));
  ("trn1_gemm_superblock_2x2"%string,
   compile_single t_trn1 TilePolicyBounded sched_superblock_2x2 "trn1_gemm_sb2x2"%string
     (mk_gemm_fn "gemm"%string 256 256 128 BFloat16 BFloat16 Binary32));
  ("trn1_gemm_dual_engine"%string,
   compile_single t_trn1 TilePolicyBounded sched_dual_engine "trn1_gemm_dual"%string
     (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32));
  ("trn1_gemm_ssa_unpin"%string,
   compile_single t_trn1 TilePolicyBounded sched_ssa_unpin "trn1_gemm_unpin"%string
     (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32));
  ("trn1_gemm_transposed"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_gemm_t"%string
     (mk_gemm_t_lhs_fn "gemm_t"%string 64 128 64));
  ("trn1_bmm"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_bmm"%string
     (mk_bmm_fn "bmm"%string 2 64 64 64));
  ("trn2_gemm_lnc2"%string,
   compile_single t_trn2 TilePolicyBounded sched_lnc2 "trn2_gemm_lnc2"%string
     (mk_gemm_fn "gemm"%string 256 128 128 BFloat16 BFloat16 Binary32));
  ("trn2_gemm_fp8_double_row"%string,
   compile_single t_trn2 TilePolicyBounded sched_fp8_dr "trn2_gemm_fp8"%string
     (mk_gemm_fn "gemm_fp8"%string 128 128 256 Float8E4M3FN Float8E4M3FN Binary32));
  ("trn1_rmsnorm"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_rmsnorm"%string
     (mk_rmsnorm_fn "rmsnorm"%string 64 256 fp32_inv_256));
  ("trn1_softmax"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_softmax"%string
     (mk_softmax_fn "softmax"%string 64 256));
  ("trn1_silu"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_silu"%string
     fn_silu_1d);
  ("trn1_rope_pack128"%string,
   compile_single t_trn1 TilePolicyBounded sched_pack128 "trn1_rope"%string
     fn_rope_2d);
  ("trn1_adamw_se_offload"%string,
   compile_single t_trn1 TilePolicyBounded sched_se_offload "trn1_adamw"%string
     fn_adamw_3out);
  ("trn1_mamba_scan_fuse_exp"%string,
   compile_single t_trn1 TilePolicyBounded sched_fuse_exp "trn1_mamba"%string
     fn_mamba_scan);
  (* Trainium multi-stage fused slices *)
  ("trn1_fused_add_rmsnorm_gemm"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_arg"%string
     prog_add_rms_gemm fns_add_rms_gemm [0%nat; 1%nat; 2%nat] []);
  ("trn1_fused_gemm_add_rmsnorm"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_gar"%string
     prog_gemm_add_rms fns_gemm_add_rms [0%nat; 1%nat; 2%nat] []);
  ("trn1_fused_bmm_softmax"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_bsm"%string
     prog_bmm_softmax fns_bmm_softmax [0%nat; 1%nat] []);
  ("trn1_fused_swiglu"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_swiglu"%string
     prog_swiglu fns_swiglu [0%nat; 1%nat; 2%nat; 3%nat] []);
  ("trn1_fused_lora"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_lora"%string
     prog_lora fns_lora [0%nat; 1%nat; 2%nat; 3%nat] []);
  ("trn1_fused_gqa_causal_sdpa"%string,
   compile_pipe t_trn1 TilePolicyBounded sched_default "trn1_fused_sdpa"%string
     prog_gqa_causal_sdpa fns_gqa_causal_sdpa [0%nat; 1%nat; 2%nat] []);
  (* Trainium unseen generic DAGs & exact policy *)
  ("trn1_unseen_axpy_tanh"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_axpy_tanh"%string
     fn_unseen_axpy_tanh);
  ("trn1_unseen_gemm_bias_relu"%string,
   compile_single t_trn1 TilePolicyBounded sched_default "trn1_gemm_bias_relu"%string
     fn_unseen_gemm_bias_relu);
  ("trn1_exact_mul_add"%string,
   compile_single t_trn1 TilePolicyExact sched_default "trn1_exact_mul_add"%string
     fn_exact_mul_add);
  (* TPU v5e & v6e *)
  ("tpu_v5e_gemm_aligned"%string,
   compile_single t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_gemm_aligned"%string
     (mk_gemm_fn "gemm"%string 128 128 128 BFloat16 BFloat16 Binary32));
  ("tpu_v5e_gemm_ragged"%string,
   compile_single t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_gemm_ragged"%string
     (mk_gemm_fn "gemm"%string 96 100 80 BFloat16 BFloat16 Binary32));
  ("tpu_v6e_gemm_aligned"%string,
   compile_single t_tpu_v6e TilePolicyBounded sched_tpu_v6e "tpu_v6e_gemm_aligned"%string
     (mk_gemm_fn "gemm"%string 256 256 256 BFloat16 BFloat16 Binary32));
  ("tpu_v6e_gemm_ragged"%string,
   compile_single t_tpu_v6e TilePolicyBounded sched_tpu_v6e "tpu_v6e_gemm_ragged"%string
     (mk_gemm_fn "gemm"%string 160 200 140 BFloat16 BFloat16 Binary32));
  ("tpu_v5e_rmsnorm"%string,
   compile_single t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_rmsnorm"%string
     (mk_rmsnorm_fn "rmsnorm"%string 64 256 fp32_inv_256));
  ("tpu_v5e_softmax"%string,
   compile_single t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_softmax"%string
     (mk_softmax_fn "softmax"%string 64 256));
  ("tpu_v5e_fused_sdpa"%string,
   compile_pipe t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_fused_sdpa"%string
     prog_tpu_sdpa fns_tpu_sdpa [0%nat; 1%nat; 2%nat] []);
  ("tpu_v5e_unseen_axpy_tanh"%string,
   compile_single t_tpu_v5e TilePolicyBounded sched_default "tpu_v5e_axpy_tanh"%string
     fn_unseen_axpy_tanh);
  ("tpu_v5e_exact_mul_add"%string,
   compile_single t_tpu_v5e TilePolicyExact sched_default "tpu_v5e_exact_mul_add"%string
     fn_exact_mul_add)
].

(** ** 7. JSON Serializer for Python Simulator Parity Test *)

Local Open Scope string_scope.

Fixpoint join_with (sep : string) (xs : list string) : string :=
  match xs with
  | [] => ""
  | [x] => x
  | x :: rest => x ++ sep ++ join_with sep rest
  end.

Fixpoint json_escape_chars (s : string) : string :=
  match s with
  | EmptyString => EmptyString
  | String c rest =>
      let n := Ascii.nat_of_ascii c in
      let esc :=
        if Nat.eqb n 34%nat then "\"""
        else if Nat.eqb n 92%nat then "\\"
        else if Nat.eqb n 10%nat then "\n"
        else if Nat.eqb n 13%nat then "\r"
        else if Nat.eqb n 9%nat then "\t"
        else String c EmptyString in
      esc ++ json_escape_chars rest
  end.

Definition json_string (s : string) : string :=
  """" ++ json_escape_chars s ++ """".

Definition json_str_list (xs : list string) : string :=
  "[" ++ join_with "," (map json_string xs) ++ "]".

Definition json_nat_list (xs : list nat) : string :=
  "[" ++ join_with "," (map normalized_natural xs) ++ "]".

Definition artifact_to_json (art : compiled_tile_artifact) : string :=
  "{" ++
  """backend"":" ++ json_string (cta_backend art) ++ "," ++
  """ext"":" ++ json_string (cta_artifact_ext art) ++ "," ++
  """code"":" ++ json_string (cta_code art) ++ "," ++
  """manifest"":" ++ json_string (cta_manifest_json art) ++ "," ++
  """policy"":" ++ json_string (cta_policy art) ++ "," ++
  """premises"":" ++ json_str_list (cta_premises art) ++ "," ++
  """discarded"":" ++ json_nat_list (cta_discarded_bufs art) ++ "," ++
  """args"":" ++ json_nat_list (cta_arg_bufs art) ++ "," ++
  """writes"":" ++ json_nat_list (cta_write_bufs art) ++
  "}".

Definition entry_to_json (p : string * option compiled_tile_artifact) : string :=
  "{" ++ json_string (fst p) ++ ":" ++
  match snd p with
  | Some art => artifact_to_json art
  | None => "null"
  end ++ "}".

Definition parity_case_count : nat := List.length parity_cases.

Definition parity_case_json (idx : nat) : string :=
  match nth_error parity_cases idx with
  | Some p => entry_to_json p
  | None => "{}"
  end.

(** Verify in Rocq that EVERY single positive case compiled to [Some _] (zero [None]s)! *)
Definition failed_parity_case_names : list string :=
  map fst (filter (fun p => match snd p with Some _ => false | None => true end) parity_cases).

Example all_positive_parity_cases_compile :
  failed_parity_case_names = [].
Proof. vm_compute; reflexivity. Qed.
