(** * End-to-End PR 4 Compositional Lowering, Target Passes & Native Refinement Regressions

    Executable ([vm_compute]) and symbolic regression tests exercising:
    1. All 4 compositional lowering leaf families + 2-stage fused compositions
       compiled end-to-end via [compile_verified_tile_decoded] across ALL 4 tile
       targets ([trn1@v0], [trn2@v0], [tpu_v5e@v0], [tpu_v6e@v0]):
       - Leaf 1: Exact FP32 Elementwise DAG (zero premises, bit-for-bit IEEE-754)
                 and Bounded Elementwise (division / LUT / cast),
       - Leaf 2: BF16 Contraction [A @ B], pre-transposed BF16 [A^T @ B] (with
                 [TsTranspose] elision verified on Trainium), and FP8 E4M3FN
                 Contraction [A @ B],
       - Leaf 3: RowReduce [RmsNorm] and [OnlineSoftmax],
       - Leaf 4: [AffineScan] ([h_t = a_t * h_{t-1} + b_t]),
       - Compositional 2-stage Exact sequence (Elemwise + Elemwise) and
         2-stage Bounded sequence (Elemwise + BF16 Contraction).
    2. Target-local ISA passes T1..T5 firing cleanly inside
       [compile_verified_tile_decoded] when enabled via [tile_schedule_spec]
       ([tss_dual_engine_split], [tss_offload_ve_to_se], [tss_fuse_exp_scale],
       [tss_psum_banks]).
    3. Negative controls:
       - CUDA ([a100_default_target], [h100_default_target]) unconditionally rejected,
       - Invalid policy string rejected,
       - TRN2-only schedule flags ([tss_spmd_lnc2], [tss_fp8_double_row]) rejected on [trn1@v0],
       - Exact mode rejecting contraction, LUT/RowReduce, AffineScan, division,
         narrowing cast, and NKI exact rejecting [TileUnaryNeg] (while TPU Mosaic
         exact accepts native [MunNeg]),
       - Unrecognized plain sum-normalization rejected even under bounded mode.

    Zero axioms. Zero [Admitted]. Zero [Reals]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith QArith.QArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import
  Scalar ScalarOps RuntimeTypes StructuredIR NormalizedStructured NormalizedDeclarations
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary
  FloatingConversions FloatingOps FloatingSoftware.
From Kcert.Spec.machine Require Import Memref TypedMemref.
From Kcert.Spec.target Require Import Baseline MmaEnvelope MmaBFloatNumerics.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Baseline.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileKernelIR AtomicTileSemantics
  TileProgramAlloc TileScalarDag TileTargetPasses TileCompositionalLowering.
From Kcert.Emit Require Import
  NkiAtomicPrinter MosaicAtomicPrinter TileBackendCodegen.
From Kcert.Numerics.output Require Import TileNativeRefinement.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Shared Fixture Builders *)

Definition reg_1d_buf_ty (fmt : floating_format) (ext : Z) : runtime_type :=
  FloatingMemrefType fmt
    {| constraint_element := floating_format_storage fmt;
       constraint_space := GlobalSpace;
       constraint_offset := Some 0;
       constraint_extents := [Some ext];
       constraint_strides := [Some 1];
       constraint_identity := true |}.

Definition reg_mk_fn (name : string) (params : list (nat * runtime_type))
    (body : structured_region) : decoded_function :=
  {| decoded_function_symbol := name;
     decoded_function_role := ReferenceFunction;
     decoded_function_parameters := params;
     decoded_function_returns := [];
     decoded_function_attributions := [];
     decoded_function_properties :=
       {| property_visibility := None;
          property_known_block := None;
          property_known_grid := None |};
     decoded_function_region :=
       {| decoded_argument_ids := map fst params;
          decoded_argument_types := map snd params;
          decoded_local_environment := fun _ => None;
          decoded_body := body |} |}.

Definition reg_idx_const (z : Z) : scalar_operation :=
  {| scalar_instruction := Constant z;
     scalar_operands := [];
     scalar_result := Index;
     scalar_properties := [] |}.

Definition reg_idx_bin (op : binary_opcode) : scalar_operation :=
  {| scalar_instruction := Binary op;
     scalar_operands := [Index; Index];
     scalar_result := Index;
     scalar_properties := [] |}.

Definition reg_fp32_inv_64 : Z := 1015021568.  (* 0x3c800000 = 1/64 *)
Definition reg_fp32_64 : Z := floating_compute_from_integer Binary32 NearestEven 64.
Definition reg_fp32_1em5 : Z := 925353388.     (* 0x3727c5ac ~= 1e-5 *)

(** ** 2. Concrete Decoded Kernel Fixtures Across All 4 Leaf Families + Compositions *)

(** (1a) Leaf 1 — Exact FP32 Elementwise DAG: [c[i] = a[i] * b[i] + a[i]] ([N = 256]). *)
Definition reg_fn_elemwise_exact : decoded_function :=
  reg_mk_fn "reg_elemwise_exact"%string
    [(0%nat, reg_1d_buf_ty Binary32 256);
     (1%nat, reg_1d_buf_ty Binary32 256);
     (2%nat, reg_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [14%nat; 15%nat])
       (RegionDo (FloatingInstruction 17%nat (FloatBinary Binary32 NearestEven ComputeAdd) [16%nat; 14%nat])
       (RegionDo (StoreInstruction 2%nat 17%nat [13%nat])
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

(** (1b) Leaf 1 — Exact FP32 Unary Negation: [b[i] = -a[i]] ([N = 128]).
    Accepted in TPU Mosaic exact mode (native [MunNeg]), rejected in NKI exact mode
    (where NKI lowers neg via [x * -1.0], canonicalizing NaN payloads), and accepted
    in NKI bounded mode. *)
Definition reg_i32_const (z : Z) : scalar_operation :=
  {| scalar_instruction := Constant z;
     scalar_operands := [];
     scalar_result := Integer W32;
     scalar_properties := [] |}.

Definition reg_i32_bin (op : binary_opcode) : scalar_operation :=
  {| scalar_instruction := Binary op;
     scalar_operands := [Integer W32; Integer W32];
     scalar_result := Integer W32;
     scalar_properties := [] |}.

Definition reg_fn_elemwise_neg : decoded_function :=
  reg_mk_fn "reg_elemwise_neg"%string
    [(0%nat, reg_1d_buf_ty Binary32 128);
     (1%nat, reg_1d_buf_ty Binary32 128)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 128) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatBitcast false Binary32) [14%nat])
       (RegionDo (ScalarInstruction 16%nat (reg_i32_const fp32_sign_mask) [])
       (RegionDo (ScalarInstruction 17%nat (reg_i32_bin Xor) [15%nat; 16%nat])
       (RegionDo (FloatingInstruction 18%nat (FloatBitcast true Binary32) [17%nat])
       (RegionDo (StoreInstruction 1%nat 18%nat [13%nat])
       (RegionEnd YieldExit []))))))))
    (RegionEnd ReturnExit []))))).

(** (1c) Leaf 1 — Bounded FP32 Elementwise with division: [c[i] = a[i] / b[i]] ([N = 64]). *)
Definition reg_fn_elemwise_div : decoded_function :=
  reg_mk_fn "reg_elemwise_div"%string
    [(0%nat, reg_1d_buf_ty Binary32 64);
     (1%nat, reg_1d_buf_ty Binary32 64);
     (2%nat, reg_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeDivide) [14%nat; 15%nat])
       (RegionDo (StoreInstruction 2%nat 16%nat [13%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit []))))).

(** (1d) Leaf 1 — Bounded FP32 -> BF16 narrowing cast ([N = 64]). *)
Definition reg_fn_narrow_cast : decoded_function :=
  reg_mk_fn "reg_narrow_cast"%string
    [(0%nat, reg_1d_buf_ty Binary32 64);
     (1%nat, reg_1d_buf_ty BFloat16 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatConvert Binary32 BFloat16 NearestEven false) [14%nat])
       (RegionDo (StoreInstruction 1%nat 15%nat [13%nat])
       (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []))))).

(** (1e) Leaf 1 — Bounded Elementwise [exp(a[i] * 0.5)] (exercises T4 VE->SE offload and T5b exp-scale fusion). *)
Definition reg_fp32_half : Z := 1056964608. (* 0x3f000000 = 0.5 *)

Definition reg_fn_elemwise_scale_exp : decoded_function :=
  reg_mk_fn "reg_elemwise_scale_exp"%string
    [(0%nat, reg_1d_buf_ty Binary32 128);
     (1%nat, reg_1d_buf_ty Binary32 128)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 128) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatConstant Binary32 reg_fp32_half) [])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [14%nat; 15%nat])
       (RegionDo (FloatingInstruction 17%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [16%nat])
       (RegionDo (StoreInstruction 1%nat 17%nat [13%nat])
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

(** (2a) Leaf 2 — BF16 Contraction [C = A @ B] ([64 x 64] logical [[m, k]] LHS). *)
Definition reg_fn_bf16_matmul_mk : decoded_function :=
  reg_mk_fn "reg_bf16_matmul_mk"%string
    [(0%nat, reg_1d_buf_ty BFloat16 4096);
     (1%nat, reg_1d_buf_ty BFloat16 4096);
     (2%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (2b) Leaf 2 — Pre-transposed BF16 Contraction [C = A^T @ B] ([64 x 64] [[k, m]] LHS). *)
Definition reg_fn_bf16_matmul_km : decoded_function :=
  reg_mk_fn "reg_bf16_matmul_km"%string
    [(0%nat, reg_1d_buf_ty BFloat16 4096);
     (1%nat, reg_1d_buf_ty BFloat16 4096);
     (2%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 20%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (2c) Leaf 2 — FP8 E4M3FN Contraction [C = A @ B] ([64 x 64]). *)
Definition reg_fn_fp8_matmul_mk : decoded_function :=
  reg_mk_fn "reg_fp8_matmul_mk"%string
    [(0%nat, reg_1d_buf_ty Float8E4M3FN 4096);
     (1%nat, reg_1d_buf_ty Float8E4M3FN 4096);
     (2%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert Float8E4M3FN Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert Float8E4M3FN Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (2d) Leaf 2 — Multi-K-Chunk BF16 Contraction [C = A @ B] ([64 x 1280] @ [1280 x 64],
    10 K-chunks of 128, logical [[m, k]] LHS). Exercises T2 transpose PSUM bank rotation
    end-to-end with [tss_psum_banks = 8] on [trn1@v0] with zero bank-0 collision! *)
Definition reg_fn_bf16_matmul_k1280 : decoded_function :=
  reg_mk_fn "reg_bf16_matmul_k1280"%string
    [(0%nat, reg_1d_buf_ty BFloat16 81920);
     (1%nat, reg_1d_buf_ty BFloat16 81920);
     (2%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 1280) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 13%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [20%nat; 13%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])))))).

(** (3a) Leaf 3 — RowReduce [RmsNorm] ([128 x 64] with 1D weight [w[c]]; 128 rows matches
    Trainium SBUF's 128-partition [stream_shuffle] broadcast constraint M2). *)
Definition reg_fn_rmsnorm : decoded_function :=
  reg_mk_fn "reg_rmsnorm_128x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 8192);
     (1%nat, reg_1d_buf_ty Binary32 64);
     (2%nat, reg_1d_buf_ty Binary32 8192)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 128) [])
    (RegionDo (ForInstruction 10%nat 13%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 reg_fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 reg_fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (reg_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (LoadInstruction 41%nat 1%nat [37%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (FloatingInstruction 43%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [42%nat; 41%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [39%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit [])))))).

(** (3a') Leaf 3 — RowReduce [RmsNorm] ([128 x 64]) using [ss / 64.0] division form
    (verifies MEDIUM-1 division-by-cols recognition end-to-end through NKI codegen). *)
Definition reg_fn_rmsnorm_div_cols : decoded_function :=
  reg_mk_fn "reg_rmsnorm_div_cols_128x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 8192);
     (1%nat, reg_1d_buf_ty Binary32 64);
     (2%nat, reg_1d_buf_ty Binary32 8192)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 128) [])
    (RegionDo (ForInstruction 10%nat 13%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 reg_fp32_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeDivide) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 reg_fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (reg_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (LoadInstruction 41%nat 1%nat [37%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (FloatingInstruction 43%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [42%nat; 41%nat])
          (RegionDo (StoreInstruction 2%nat 43%nat [39%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit [])))))).

(** (3a'') Leaf 3 — RowReduce [RmsNorm] ([128 x 64]) without 1D weight (pure [TscRef] row-vector
    broadcast on both Trainium NKI and TPU Mosaic). *)
Definition reg_fn_rmsnorm_noweight : decoded_function :=
  reg_mk_fn "reg_rmsnorm_noweight_128x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 8192);
     (1%nat, reg_1d_buf_ty Binary32 8192)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 128) [])
    (RegionDo (ForInstruction 10%nat 13%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 27%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 28%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 reg_fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 reg_fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (reg_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (StoreInstruction 1%nat 42%nat [39%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit [])))))).

(** (3b) Leaf 3 — RowReduce [OnlineSoftmax] ([64 x 64]). *)
Definition reg_fn_online_softmax : decoded_function :=
  reg_mk_fn "reg_softmax_64x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_neg_inf) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatCompare Binary32 FloatOrderedGreater) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatSelect Binary32) [28%nat; 27%nat; 23%nat])
          (RegionEnd YieldExit [29%nat])))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 31%nat [32%nat] [30%nat] [33%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 34%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Add) [34%nat; 31%nat])
          (RegionDo (LoadInstruction 36%nat 0%nat [35%nat])
          (RegionDo (FloatingInstruction 37%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [36%nat; 24%nat])
          (RegionDo (FloatingInstruction 38%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [37%nat])
          (RegionDo (FloatingInstruction 39%nat (FloatBinary Binary32 NearestEven ComputeAdd) [32%nat; 38%nat])
          (RegionEnd YieldExit [39%nat]))))))))
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 40%nat [] [] [] []
          (RegionDo (ScalarInstruction 41%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 42%nat (reg_idx_bin Add) [41%nat; 40%nat])
          (RegionDo (LoadInstruction 43%nat 0%nat [42%nat])
          (RegionDo (FloatingInstruction 44%nat (FloatBinary Binary32 NearestEven ComputeSubtract) [43%nat; 24%nat])
          (RegionDo (FloatingInstruction 45%nat (FloatSoftwareUnary SoftwareFP32ExpV2) [44%nat])
          (RegionDo (FloatingInstruction 46%nat (FloatBinary Binary32 NearestEven ComputeDivide) [45%nat; 33%nat])
          (RegionDo (StoreInstruction 1%nat 46%nat [42%nat])
          (RegionEnd YieldExit [])))))))))
       (RegionEnd YieldExit [])))))))
    (RegionEnd ReturnExit []))))).

(** (4) Leaf 4 — [AffineScan] ([h_t = a_t * h_{t-1} + b_t], [R = 32, T = 16]). *)
Definition reg_fn_affine_scan : decoded_function :=
  reg_mk_fn "reg_affine_scan_32x16"%string
    [(0%nat, reg_1d_buf_ty Binary32 512);
     (1%nat, reg_1d_buf_ty Binary32 512);
     (2%nat, reg_1d_buf_ty Binary32 32);
     (3%nat, reg_1d_buf_ty Binary32 512)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 32) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 16) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 13%nat 20%nat [] [] [] []
       (RegionDo (LoadInstruction 21%nat 2%nat [20%nat])
       (RegionDo (ForInstruction 10%nat 12%nat 13%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 12%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (LoadInstruction 28%nat 1%nat [26%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [27%nat; 23%nat])
          (RegionDo (FloatingInstruction 30%nat (FloatBinary Binary32 NearestEven ComputeAdd) [29%nat; 28%nat])
          (RegionDo (StoreInstruction 3%nat 30%nat [26%nat])
          (RegionEnd YieldExit [30%nat])))))))))
       (RegionEnd YieldExit []))))
    (RegionEnd ReturnExit [])))))).

(** (5a) Compositional 2-stage Exact sequence: Stage 1 [d = a + b], Stage 2 [e = d * a]. *)
Definition reg_fn_two_stage_exact : decoded_function :=
  reg_mk_fn "reg_two_stage_exact"%string
    [(0%nat, reg_1d_buf_ty Binary32 256);
     (1%nat, reg_1d_buf_ty Binary32 256);
     (2%nat, reg_1d_buf_ty Binary32 256);
     (3%nat, reg_1d_buf_ty Binary32 256)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 256) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 0%nat [13%nat])
       (RegionDo (LoadInstruction 15%nat 1%nat [13%nat])
       (RegionDo (FloatingInstruction 16%nat (FloatBinary Binary32 NearestEven ComputeAdd) [14%nat; 15%nat])
       (RegionDo (StoreInstruction 2%nat 16%nat [13%nat])
       (RegionEnd YieldExit []))))))
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [] [] [] []
       (RegionDo (LoadInstruction 24%nat 2%nat [23%nat])
       (RegionDo (LoadInstruction 25%nat 0%nat [23%nat])
       (RegionDo (FloatingInstruction 26%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 25%nat])
       (RegionDo (StoreInstruction 3%nat 26%nat [23%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit [])))))).

(** (5b) Compositional 2-stage Bounded sequence: Stage 1 Elemwise + Stage 2 BF16 Contraction. *)
Definition reg_fn_two_stage_ew_mm : decoded_function :=
  reg_mk_fn "reg_two_stage_ew_mm"%string
    [(0%nat, reg_1d_buf_ty BFloat16 4096);
     (1%nat, reg_1d_buf_ty BFloat16 4096);
     (2%nat, reg_1d_buf_ty Binary32 4096);
     (3%nat, reg_1d_buf_ty Binary32 64);
     (4%nat, reg_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 13%nat [] [] [] []
       (RegionDo (LoadInstruction 14%nat 3%nat [13%nat])
       (RegionDo (FloatingInstruction 15%nat (FloatBinary Binary32 NearestEven ComputeAdd) [14%nat; 14%nat])
       (RegionDo (StoreInstruction 4%nat 15%nat [13%nat])
       (RegionEnd YieldExit [])))))
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])))))).

(** (6) Negative control: plain sum-normalization ([acc + x] instead of [acc + x * x]). *)
Definition reg_fn_neg_plain_sum_norm : decoded_function :=
  reg_mk_fn "reg_neg_plain_sum_norm"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_pos_zero) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 29%nat (FloatBinary Binary32 NearestEven ComputeAdd) [23%nat; 27%nat])
          (RegionEnd YieldExit [29%nat]))))))
       (RegionDo (FloatingInstruction 30%nat (FloatConstant Binary32 reg_fp32_inv_64) [])
       (RegionDo (FloatingInstruction 31%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [24%nat; 30%nat])
       (RegionDo (FloatingInstruction 32%nat (FloatConstant Binary32 reg_fp32_1em5) [])
       (RegionDo (FloatingInstruction 33%nat (FloatBinary Binary32 NearestEven ComputeAdd) [31%nat; 32%nat])
       (RegionDo (FloatingInstruction 34%nat (FloatUnary Binary32 NearestEven ComputeSqrt) [33%nat])
       (RegionDo (FloatingInstruction 35%nat (FloatConstant Binary32 fp32_pos_one) [])
       (RegionDo (FloatingInstruction 36%nat (FloatBinary Binary32 NearestEven ComputeDivide) [35%nat; 34%nat])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 37%nat [] [] [] []
          (RegionDo (ScalarInstruction 38%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 39%nat (reg_idx_bin Add) [38%nat; 37%nat])
          (RegionDo (LoadInstruction 40%nat 0%nat [39%nat])
          (RegionDo (FloatingInstruction 42%nat (FloatBinary Binary32 NearestEven ComputeMultiply) [40%nat; 36%nat])
          (RegionDo (StoreInstruction 1%nat 42%nat [39%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit []))))))))))))
    (RegionEnd ReturnExit []))))).

(** Helper: verify a compiled artifact has expected backend, policy, LNC cores,
    non-empty emitted code & manifest JSON, and (when exact) empty premises. *)
Definition reg_art_ok (o : option compiled_tile_artifact)
    (exp_be exp_pol : string) (exp_lnc : Z) (expect_no_premises : bool) : bool :=
  match o with
  | None => false
  | Some a =>
      String.eqb (cta_backend a) exp_be &&
      String.eqb (cta_policy a) exp_pol &&
      Z.eqb (cta_lnc_cores a) exp_lnc &&
      negb (String.eqb (cta_code a) ""%string) &&
      negb (String.eqb (cta_manifest_json a) ""%string) &&
      (if expect_no_premises then
         match cta_premises a with [] => true | _ => false end
       else true)
  end.

Definition reg_trn1 := trn1_default_target "dev"%string.
Definition reg_trn2 := trn2_default_target "dev"%string.
Definition reg_v5e  := tpu_v5e_default_target "dev"%string.
Definition reg_v6e  := tpu_v6e_default_target "dev"%string.
Definition reg_a100 := a100_default_target "dev"%string.
Definition reg_h100 := h100_default_target "dev"%string.

(** ** 3. End-to-End Positive Regressions: All 4 Leaf Families & 2-Stage Compositions Across All 4 Targets *)

Theorem reg_leaf1_elemwise_all_targets :
  (* Exact Elemwise DAG -> zero premises on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  (* Bounded Elemwise scale+exp on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_elemwise_scale_exp)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_elemwise_scale_exp)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_elemwise_scale_exp)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_elemwise_scale_exp)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* Bounded Elemwise division on TPU Mosaic (native VPU MbinDiv); NKI fails closed (no hw div ALU) *)
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_elemwise_div)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_elemwise_div)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_elemwise_div = None /\
  (* Bounded narrowing cast FP32 -> BF16 on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_narrow_cast)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_narrow_cast)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_narrow_cast)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_narrow_cast)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* Unary negation: TPU Mosaic exact accepts native MunNeg; NKI bounded accepts it *)
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_elemwise_neg)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_elemwise_neg)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_elemwise_neg)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_elemwise_neg)
    "neuron-nki"%string "bounded"%string 1 false = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem reg_leaf2_contractions_all_targets :
  (* BF16 A @ B across all 4 targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* Pre-transposed BF16 A^T @ B across all 4 targets + TsTranspose elision on Trainium *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_km)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_km)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_km)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_km)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded reg_fn_bf16_matmul_km with
   | Some tp => negb (tile_stmts_has_transposeb (tp_body tp))
   | None => false
   end) = true /\
  (* FP8 E4M3FN A @ B on Trainium NKI; TPU Mosaic fails closed on non-BF16 MXU *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_fp8_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_fp8_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_fp8_matmul_mk = None /\
  compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_fp8_matmul_mk = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem reg_leaf3_row_reduce_all_targets :
  (* RMSNorm (128x64, with 1D weight) compiles end-to-end across all 4 targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* RMSNorm (128x64, without weight) compiles end-to-end across all 4 targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_noweight)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_noweight)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_noweight)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_noweight)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* RMSNorm (128x64, ss / 64.0 form) compiles end-to-end on TPU v5e & v6e *)
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_div_cols)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_div_cols)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* OnlineSoftmax (64x64) compiles end-to-end across all 4 targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_online_softmax)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_online_softmax)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_online_softmax)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_online_softmax)
    "mosaic-tpu"%string "bounded"%string 1 false = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem reg_leaf4_scan_and_compositions_all_targets :
  (* AffineScan on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_affine_scan)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_affine_scan)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_affine_scan)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_affine_scan)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  (* 2-stage Exact sequence (Elemwise + Elemwise) -> zero premises on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_two_stage_exact)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_two_stage_exact)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_two_stage_exact)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_two_stage_exact)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  (* 2-stage Bounded sequence (Elemwise + BF16 Contraction) on all 4 tile targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_two_stage_ew_mm)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_two_stage_ew_mm)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_two_stage_ew_mm)
    "mosaic-tpu"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_two_stage_ew_mm)
    "mosaic-tpu"%string "bounded"%string 1 false = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 4. Target Passes T1..T5 Inside [compile_verified_tile_decoded] *)

Definition reg_sched_all_passes : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat;
     tss_superblock_n := 1%nat;
     tss_double_buffer := true;
     tss_psum_banks := 8%nat;
     tss_hoist_readonly := false;
     tss_dual_engine_split := Some 0%Z;
     tss_offload_ve_to_se := true;
     tss_pack_128 := false;
     tss_fuse_exp_scale := true;
     tss_spmd_lnc2 := false;
     tss_fp8_double_row := false;
     tss_sbuf_ssa_unpin := false |}.

Definition reg_sched_trn2_lnc2 : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat;
     tss_superblock_n := 1%nat;
     tss_double_buffer := true;
     tss_psum_banks := 8%nat;
     tss_hoist_readonly := false;
     tss_dual_engine_split := Some 4%Z;
     tss_offload_ve_to_se := true;
     tss_pack_128 := false;
     tss_fuse_exp_scale := true;
     tss_spmd_lnc2 := true;
     tss_fp8_double_row := false;
     tss_sbuf_ssa_unpin := false |}.

Definition reg_sched_trn2_fp8_dr : tile_schedule_spec :=
  {| tss_superblock_m := 1%nat;
     tss_superblock_n := 1%nat;
     tss_double_buffer := true;
     tss_psum_banks := 8%nat;
     tss_hoist_readonly := false;
     tss_dual_engine_split := None;
     tss_offload_ve_to_se := false;
     tss_pack_128 := false;
     tss_fuse_exp_scale := false;
     tss_spmd_lnc2 := false;
     tss_fp8_double_row := true;
     tss_sbuf_ssa_unpin := false |}.

(** Check whether a [tile_stmt] list contains an [TsAccumDrain] with [use_se = true] (T3),
    or [TsElemScalar]/[TsElemUnaryExact] with [use_se = true] (T4), or [TsElemLut] with
    fused [scale = Some _] (T5b), or [TsActReduce] (T5c). *)
Fixpoint reg_stmt_any (p : tile_stmt -> bool) (st : tile_stmt) {struct st} : bool :=
  let fix go (xs : list tile_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: rest => reg_stmt_any p s || go rest
    end in
  p st ||
  match st with
  | TsFor _ _ _ _ _ b => go b
  | TsIf _ tb eb => go tb || go eb
  | _ => false
  end.

Definition reg_stmts_any (p : tile_stmt -> bool) (xs : list tile_stmt) : bool :=
  existsb (reg_stmt_any p) xs.

Definition reg_stmts_has_se_drain (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsAccumDrain _ _ _ _ _ _ true => true | _ => false end) xs.

Definition reg_stmts_has_se_elem (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with
                          | TsElemScalar _ _ _ _ _ true _ => true
                          | TsElemUnaryExact _ _ _ true _ => true
                          | _ => false
                          end) xs.

Definition reg_stmts_has_fused_lut (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsElemLut _ _ _ (Some _) _ _ _ => true | _ => false end) xs.

Definition reg_stmts_has_act_reduce (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsActReduce _ _ _ _ _ _ _ _ => true | _ => false end) xs.

(** Concrete tile program containing adjacent [TsElemScalar TileBinMul] +
    [TsElemLut TileLutExp None] to prove T5b ([pass_local_isa_fusion_stmts])
    transitions [reg_stmts_has_fused_lut] from [false] to [true]. *)
Definition reg_tp_t5b_scale_exp : tile_program :=
  let r_in  := mk_tile_ref (TbrHbm 0%nat "in"%string) [] in
  let r_out := mk_tile_ref (TbrHbm 1%nat "out"%string) [] in
  let r_x   := mk_tile_ref (TbrTile 1%nat "x"%string) [] in
  let r_tmp := mk_tile_ref (TbrTile 2%nat "tmp"%string) [] in
  let r_y   := mk_tile_ref (TbrTile 3%nat "y"%string) [] in
  {| tp_name := "reg_t5b_scale_exp"%string;
     tp_arch := "nc_v2"%string;
     tp_hbm_decls :=
       [ {| thd_buf_id := 0%nat; thd_name := "in"%string;
            thd_shape := [TixConst 128%Z; TixConst 128%Z];
            thd_static_shape := [128%nat; 128%nat];
            thd_dt := TileF32; thd_is_output := false; thd_shared := false |};
         {| thd_buf_id := 1%nat; thd_name := "out"%string;
            thd_shape := [TixConst 128%Z; TixConst 128%Z];
            thd_static_shape := [128%nat; 128%nat];
            thd_dt := TileF32; thd_is_output := true; thd_shared := false |} ];
     tp_param_names := ["in"%string];
     tp_return_names := ["out"%string];
     tp_arg_bufs := [0%nat];
     tp_written_bufs := [1%nat];
     tp_discarded_bufs := [];
     tp_lnc_cores := 1%Z;
     tp_sbuf_ssa_unpin := false;
     tp_body :=
       [ TsAllocTile 1%nat "x"%string 128%nat [128%nat] TileF32 false;
         TsAllocTile 2%nat "tmp"%string 128%nat [128%nat] TileF32 false;
         TsAllocTile 3%nat "y"%string 128%nat [128%nat] TileF32 false;
         TsHbmLoad r_x r_in 128%nat 128%nat false;
         TsElemScalar r_tmp r_x TileBinMul (TscRatio 1%Z 2%Z) None false (Some (128%nat, 128%nat));
         TsElemLut r_y r_tmp TileLutExp None None false (Some (128%nat, 128%nat));
         TsHbmStore r_out r_y 128%nat 128%nat;
         TsFreeTile 3%nat;
         TsFreeTile 2%nat;
         TsFreeTile 1%nat ] |}.

Theorem reg_target_passes_t1_to_t5_e2e :
  (* T1..T5 enabled end-to-end on Trainium for BF16 matmul, RMSNorm, scale+exp, neg, exact elemwise *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_all_passes reg_fn_bf16_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_all_passes reg_fn_rmsnorm)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_all_passes reg_fn_elemwise_scale_exp)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_all_passes reg_fn_elemwise_neg)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string reg_sched_all_passes reg_fn_elemwise_exact)
    "neuron-nki"%string "exact"%string 1 true = true /\
  (* T3 dual-engine drain actually fires on lowered BF16 matmul with split = Some 0 *)
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded reg_fn_bf16_matmul_mk with
   | Some tp0 => reg_stmts_has_se_drain (tp_body (run_tile_target_passes reg_sched_all_passes TilePolicyBounded tp0))
   | None => false
   end) = true /\
  (* T4 VE->SE offload actually fires on lowered unary negation (TsElemUnaryExact TileUnaryNeg -> use_se=true) *)
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded reg_fn_elemwise_neg with
   | Some tp0 => reg_stmts_has_se_elem (tp_body (run_tile_target_passes reg_sched_all_passes TilePolicyBounded tp0))
   | None => false
   end) = true /\
  (* T5b exp-scale fusion (pass_local_isa_fusion_stmts) transitions reg_stmts_has_fused_lut
     from false (before run_tile_target_passes) to true (after run_tile_target_passes)
     on a concrete TsElemScalar TileBinMul + TsElemLut TileLutExp None tile program *)
  reg_stmts_has_fused_lut (tp_body reg_tp_t5b_scale_exp) = false /\
  reg_stmts_has_fused_lut (tp_body (run_tile_target_passes reg_sched_all_passes TilePolicyBounded reg_tp_t5b_scale_exp)) = true /\
  (* T5c act-reduce fusion actually fires end-to-end on lowered RMSNorm (128x64):
     transitions reg_stmts_has_act_reduce from false to true *)
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded reg_fn_rmsnorm with
   | Some tp0 =>
       negb (reg_stmts_has_act_reduce (tp_body tp0)) &&
       reg_stmts_has_act_reduce (tp_body (run_tile_target_passes reg_sched_all_passes TilePolicyBounded tp0))
   | None => false
   end) = true /\
  (* HIGH-3: Multi-K-chunk BF16 GEMM (K = 1280, 10 K-chunks) on trn1@v0 with tss_psum_banks = 8
     compiles end-to-end through compile_verified_tile_decoded with zero bank-0 collision *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_k1280)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  (* MEDIUM-1: RMSNorm (128x64) using ss / 64.0 division compiles end-to-end on trn1@v0 *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_rmsnorm_div_cols)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  (* TRN2-only schedule flags accepted on trn2@v0 *)
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string reg_sched_trn2_lnc2 reg_fn_bf16_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "bounded"%string reg_sched_trn2_fp8_dr reg_fn_fp8_matmul_mk)
    "neuron-nki"%string "bounded"%string 1 false = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 5. Negative Controls (Target Isolation, Policy Gating, Exact Safety, Unrecognized Shapes) *)

Theorem reg_negative_controls :
  (* CUDA targets unconditionally rejected *)
  compile_verified_tile_decoded reg_a100 "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact = None /\
  compile_verified_tile_decoded reg_h100 "exact"%string default_tile_schedule_spec reg_fn_elemwise_exact = None /\
  compile_verified_tile_decoded reg_a100 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk = None /\
  compile_verified_tile_decoded reg_h100 "bounded"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk = None /\
  (* Invalid policy string rejected *)
  compile_verified_tile_decoded reg_trn1 "fast"%string default_tile_schedule_spec reg_fn_elemwise_exact = None /\
  compile_verified_tile_decoded reg_v5e ""%string default_tile_schedule_spec reg_fn_elemwise_exact = None /\
  (* TRN2-only flags rejected on trn1@v0 *)
  compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_trn2_lnc2 reg_fn_bf16_matmul_mk = None /\
  compile_verified_tile_decoded reg_trn1 "bounded"%string reg_sched_trn2_fp8_dr reg_fn_fp8_matmul_mk = None /\
  (* Exact mode rejects contraction, LUT/RowReduce, AffineScan, division, narrowing cast *)
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk = None /\
  compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_bf16_matmul_mk = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_fp8_matmul_mk = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_rmsnorm = None /\
  compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_online_softmax = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_affine_scan = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_elemwise_div = None /\
  compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_elemwise_div = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_narrow_cast = None /\
  compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_narrow_cast = None /\
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_elemwise_scale_exp = None /\
  (* NKI exact mode rejects TileUnaryNeg (NaN-payload canonicalization via x * -1.0) *)
  compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_elemwise_neg = None /\
  compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_elemwise_neg = None /\
  (* Unrecognized plain sum-normalization rejected even in bounded mode *)
  compile_verified_tile_decoded reg_trn1 "bounded"%string default_tile_schedule_spec reg_fn_neg_plain_sum_norm = None /\
  compile_verified_tile_decoded reg_trn2 "bounded"%string default_tile_schedule_spec reg_fn_neg_plain_sum_norm = None /\
  compile_verified_tile_decoded reg_v5e "bounded"%string default_tile_schedule_spec reg_fn_neg_plain_sum_norm = None /\
  compile_verified_tile_decoded reg_v6e "bounded"%string default_tile_schedule_spec reg_fn_neg_plain_sum_norm = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 6. PR 6 Extensions: Exact Transpose / Row-Broadcast / Row-Max, Multi-Stage Exact Composition,
       Bounded Online SDPA & Refinement Theorem Witnesses *)

(** (6a) Exact 2D Transpose: [out[j * 64 + i] = in[i * 64 + j]] ([64 x 64] FP32). *)
Definition reg_fn_exact_transpose : decoded_function :=
  reg_mk_fn "reg_exact_transpose_64x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 4096)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (ScalarInstruction 22%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 23%nat (reg_idx_bin Add) [22%nat; 21%nat])
          (RegionDo (LoadInstruction 24%nat 0%nat [23%nat])
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [21%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 20%nat])
          (RegionDo (StoreInstruction 1%nat 24%nat [26%nat])
          (RegionEnd YieldExit []))))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

(** (6b) Exact 2D Row Broadcast: [out[i * 64 + j] = in[j]] ([128 x 64] FP32). *)
Definition reg_fn_exact_row_broadcast : decoded_function :=
  reg_mk_fn "reg_exact_row_bcast_128x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 64);
     (1%nat, reg_1d_buf_ty Binary32 8192)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 128) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 13%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 13%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 12%nat 13%nat 21%nat [] [] [] []
          (RegionDo (LoadInstruction 22%nat 0%nat [21%nat])
          (RegionDo (ScalarInstruction 23%nat (reg_idx_bin Mul) [20%nat; 12%nat])
          (RegionDo (ScalarInstruction 24%nat (reg_idx_bin Add) [23%nat; 21%nat])
          (RegionDo (StoreInstruction 1%nat 22%nat [24%nat])
          (RegionEnd YieldExit []))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit [])))))).

(** (6c1) Exact 2D Row-Max Reduction — Mode A ([-inf] init, [0..64), NaN-propagating IEEE max). *)
Definition reg_fn_exact_row_max_mode_a : decoded_function :=
  reg_mk_fn "reg_exact_row_max_a_64x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (FloatingInstruction 21%nat (FloatConstant Binary32 fp32_neg_inf) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatConstant Binary32 (floating_compute_nan Binary32)) [])
          (RegionDo (FloatingInstruction 29%nat (FloatCompare Binary32 FloatUnordered) [23%nat; 27%nat])
          (RegionDo (FloatingInstruction 30%nat (FloatCompare Binary32 FloatOrderedGreater) [23%nat; 27%nat])
          (RegionDo (FloatingInstruction 31%nat (FloatSelect Binary32) [30%nat; 23%nat; 27%nat])
          (RegionDo (FloatingInstruction 32%nat (FloatSelect Binary32) [29%nat; 28%nat; 31%nat])
          (RegionEnd YieldExit [32%nat]))))))))))
       (RegionDo (StoreInstruction 1%nat 24%nat [20%nat])
       (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []))))).

(** (6c2) Exact 2D Row-Max Reduction — Mode B ([in[r*64 + 0]] init, [1..64), NaN-propagating IEEE max). *)
Definition reg_fn_exact_row_max_mode_b : decoded_function :=
  reg_mk_fn "reg_exact_row_max_b_64x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ScalarInstruction 19%nat (reg_idx_bin Mul) [20%nat; 11%nat])
       (RegionDo (LoadInstruction 21%nat 0%nat [19%nat])
       (RegionDo (ForInstruction 12%nat 11%nat 12%nat 22%nat [23%nat] [21%nat] [24%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 22%nat])
          (RegionDo (LoadInstruction 27%nat 0%nat [26%nat])
          (RegionDo (FloatingInstruction 28%nat (FloatConstant Binary32 (floating_compute_nan Binary32)) [])
          (RegionDo (FloatingInstruction 29%nat (FloatCompare Binary32 FloatUnordered) [23%nat; 27%nat])
          (RegionDo (FloatingInstruction 30%nat (FloatCompare Binary32 FloatOrderedGreater) [23%nat; 27%nat])
          (RegionDo (FloatingInstruction 31%nat (FloatSelect Binary32) [30%nat; 23%nat; 27%nat])
          (RegionDo (FloatingInstruction 32%nat (FloatSelect Binary32) [29%nat; 28%nat; 31%nat])
          (RegionEnd YieldExit [32%nat]))))))))))
       (RegionDo (StoreInstruction 1%nat 24%nat [20%nat])
       (RegionEnd YieldExit []))))))
    (RegionEnd ReturnExit []))))).

(** (6d) Multi-Stage Exact Composition: Transpose [t = in^T] + Elemwise [u = t + t] + RowMax [out = rowmax(u)]. *)
Definition reg_fn_exact_multistage_tr_ew_rm : decoded_function :=
  reg_mk_fn "reg_exact_tr_ew_rm_64x64"%string
    [(0%nat, reg_1d_buf_ty Binary32 4096);
     (1%nat, reg_1d_buf_ty Binary32 4096);
     (2%nat, reg_1d_buf_ty Binary32 4096);
     (3%nat, reg_1d_buf_ty Binary32 64)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 64) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (* Stage 1: Exact 2D Transpose buf 0 -> buf 1 *)
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (ScalarInstruction 22%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 23%nat (reg_idx_bin Add) [22%nat; 21%nat])
          (RegionDo (LoadInstruction 24%nat 0%nat [23%nat])
          (RegionDo (ScalarInstruction 25%nat (reg_idx_bin Mul) [21%nat; 11%nat])
          (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Add) [25%nat; 20%nat])
          (RegionDo (StoreInstruction 1%nat 24%nat [26%nat])
          (RegionEnd YieldExit []))))))))
       (RegionEnd YieldExit [])))
    (* Stage 2: Exact 2D Elementwise Add buf 1 + buf 1 -> buf 2 *)
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 30%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 31%nat [] [] [] []
          (RegionDo (ScalarInstruction 32%nat (reg_idx_bin Mul) [30%nat; 11%nat])
          (RegionDo (ScalarInstruction 33%nat (reg_idx_bin Add) [32%nat; 31%nat])
          (RegionDo (LoadInstruction 34%nat 1%nat [33%nat])
          (RegionDo (FloatingInstruction 35%nat (FloatBinary Binary32 NearestEven ComputeAdd) [34%nat; 34%nat])
          (RegionDo (StoreInstruction 2%nat 35%nat [33%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (* Stage 3: Exact 2D Row-Max buf 2 -> buf 3 *)
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 40%nat [] [] [] []
       (RegionDo (FloatingInstruction 41%nat (FloatConstant Binary32 fp32_neg_inf) [])
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 42%nat [43%nat] [41%nat] [44%nat] [FloatingType Binary32]
          (RegionDo (ScalarInstruction 45%nat (reg_idx_bin Mul) [40%nat; 11%nat])
          (RegionDo (ScalarInstruction 46%nat (reg_idx_bin Add) [45%nat; 42%nat])
          (RegionDo (LoadInstruction 47%nat 2%nat [46%nat])
          (RegionDo (FloatingInstruction 48%nat (FloatConstant Binary32 (floating_compute_nan Binary32)) [])
          (RegionDo (FloatingInstruction 49%nat (FloatCompare Binary32 FloatUnordered) [43%nat; 47%nat])
          (RegionDo (FloatingInstruction 50%nat (FloatCompare Binary32 FloatOrderedGreater) [43%nat; 47%nat])
          (RegionDo (FloatingInstruction 51%nat (FloatSelect Binary32) [50%nat; 43%nat; 47%nat])
          (RegionDo (FloatingInstruction 52%nat (FloatSelect Binary32) [49%nat; 48%nat; 51%nat])
          (RegionEnd YieldExit [52%nat]))))))))))
       (RegionDo (StoreInstruction 3%nat 44%nat [40%nat])
       (RegionEnd YieldExit [])))))
    (RegionEnd ReturnExit []))))))).

Definition reg_stmts_has_exact_transpose (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsTranspose _ _ _ _ _ _ _ true => true | _ => false end) xs.

Definition reg_stmts_has_bcast_row (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsBroadcastRow _ _ _ _ _ => true | _ => false end) xs.

Definition reg_stmts_has_row_max (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsRowReduce _ _ TileRedMax _ _ _ => true | _ => false end) xs.

Fixpoint reg_stmt_exact_transpose_dims (st : tile_stmt) {struct st} : list (nat * nat) :=
  let fix go (xs : list tile_stmt) {struct xs} : list (nat * nat) :=
    match xs with
    | [] => []
    | s :: rest => reg_stmt_exact_transpose_dims s ++ go rest
    end in
  match st with
  | TsTranspose _ _ _ _ p f _ true => [(p, f)]
  | TsFor _ _ _ _ _ b => go b
  | TsIf _ tb eb => go tb ++ go eb
  | _ => []
  end.

Definition reg_collect_exact_transpose_dims (xs : list tile_stmt) : list (nat * nat) :=
  flat_map reg_stmt_exact_transpose_dims xs.

Definition reg_stmts_has_ve_recip (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsElemLut _ _ TileLutRecip _ _ true _ => true | _ => false end) xs.

Definition reg_stmts_has_se_recip (xs : list tile_stmt) : bool :=
  reg_stmts_any (fun s => match s with TsElemLut _ _ TileLutRecip _ _ false _ => true | _ => false end) xs.

Theorem reg_pr6_exact_extensions_e2e :
  (* Exact 2D Transpose emits TsTranspose ... bit_exact:=true & compiles with zero premises on all 4 targets *)
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyExact reg_fn_exact_transpose with
   | Some (tp, LrcTranspose _) => reg_stmts_has_exact_transpose (tp_body tp)
   | _ => false
   end) = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_exact_transpose)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_exact_transpose)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_exact_transpose)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_exact_transpose)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  (* Exact 2D Row Broadcast emits TsBroadcastRow, allocates on all 4 archs, & compiles exact on NKI *)
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyExact reg_fn_exact_row_broadcast with
   | Some tp => reg_stmts_has_bcast_row (tp_body tp) &&
                match allocate_tile_program "nc_v2"%string tp with Some _ => true | None => false end
   | None => false
   end) = true /\
  (match lower_normalized_to_tile "tpu_v5e"%string TilePolicyExact reg_fn_exact_row_broadcast with
   | Some tp => reg_stmts_has_bcast_row (tp_body tp) &&
                match allocate_tile_program "tpu_v5e"%string tp with Some _ => true | None => false end
   | None => false
   end) = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_exact_row_broadcast)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_exact_row_broadcast)
    "neuron-nki"%string "exact"%string 1 true = true /\
  (* Exact 2D Row-Max Mode A (-inf init) & Mode B (in[r*C] init) emit TsRowReduce TileRedMax & compile exact on all 4 targets *)
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyExact reg_fn_exact_row_max_mode_a with
   | Some (tp, LrcRowMaxExact _) => reg_stmts_has_row_max (tp_body tp)
   | _ => false
   end) = true /\
  (match lower_normalized_to_tile_certified "tpu_v5e"%string TilePolicyExact reg_fn_exact_row_max_mode_b with
   | Some (tp, LrcRowMaxExact _) => reg_stmts_has_row_max (tp_body tp)
   | _ => false
   end) = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_a)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_a)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_a)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_a)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_b)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_b)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_b)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_exact_row_max_mode_b)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  (* Multi-stage exact composition (Transpose + Elemwise + RowMax) compiles exact with zero premises on all 4 targets *)
  reg_art_ok (compile_verified_tile_decoded reg_trn1 "exact"%string default_tile_schedule_spec reg_fn_exact_multistage_tr_ew_rm)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_trn2 "exact"%string default_tile_schedule_spec reg_fn_exact_multistage_tr_ew_rm)
    "neuron-nki"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v5e "exact"%string default_tile_schedule_spec reg_fn_exact_multistage_tr_ew_rm)
    "mosaic-tpu"%string "exact"%string 1 true = true /\
  reg_art_ok (compile_verified_tile_decoded reg_v6e "exact"%string default_tile_schedule_spec reg_fn_exact_multistage_tr_ew_rm)
    "mosaic-tpu"%string "exact"%string 1 true = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (6e) Bounded Online SDPA: constructive [QArith] multi-chunk invariance + 4-target E2E compilation +
    certified Contraction & RowReduce bounded refinement witnesses. *)
Definition reg_sdpa_desc_64x256 : online_sdpa_desc :=
  mk_online_sdpa_desc 64%nat 256%nat 64%nat 64%nat 0%nat 1%nat 2%nat 3%nat.

Definition reg_sdpa_compile_summary (tgt : baseline_target) (d : online_sdpa_desc)
    : option (string * string * list string * bool) :=
  let arch := selection_architecture (selected_identity tgt) in
  match emit_online_sdpa_tile_program arch d with
  | None => None
  | Some tp =>
      match allocate_tile_program arch tp with
      | None => None
      | Some pl =>
          match compile_tile_program_to_artifact tgt TilePolicyBounded tp pl with
          | None => None
          | Some a =>
              Some (cta_backend a, cta_policy a, cta_premises a,
                    negb (String.eqb (cta_code a) ""%string) &&
                    negb (String.eqb (cta_manifest_json a) ""%string))
          end
      end
  end.

Definition reg_sdpa_logits (k : nat) : Z :=
  match k with
  | 0%nat => 1
  | 1%nat => -2
  | 2%nat => 3
  | 3%nat => 0
  | 4%nat => 5
  | _ => -1
  end.

Definition reg_sdpa_vals (k : nat) : Q :=
  match k with
  | 0%nat => (1 # 2)%Q
  | 1%nat => (-(3 # 4))%Q
  | 2%nat => (2 # 1)%Q
  | 3%nat => (-(1 # 4))%Q
  | 4%nat => (3 # 2)%Q
  | _ => (1 # 8)%Q
  end.

Theorem reg_pr6_bounded_sdpa_and_certs_e2e :
  (* Constructive QArith online-softmax multi-chunk exact agreement across non-monotone block maxima *)
  Qeq_bool (q_pow2_sdpa_chunked_output reg_sdpa_logits reg_sdpa_vals 6%nat 2%nat)
           (q_pow2_sdpa_unchunked_output reg_sdpa_logits reg_sdpa_vals 6%nat) = true /\
  Qeq_bool (q_pow2_sdpa_chunked_output reg_sdpa_logits reg_sdpa_vals 6%nat 4%nat)
           (q_pow2_sdpa_unchunked_output reg_sdpa_logits reg_sdpa_vals 6%nat) = true /\
  (* Multi-KV-chunk pure-SSA Online SDPA (64x256x64x64) compiles end-to-end across all 4 tile targets *)
  reg_sdpa_compile_summary reg_trn1 reg_sdpa_desc_64x256 =
    Some ("neuron-nki"%string, "bounded"%string,
          ["trn_nc_matmul_bf16_conformance"%string; "trn_activation_conformance"%string], true) /\
  reg_sdpa_compile_summary reg_trn2 reg_sdpa_desc_64x256 =
    Some ("neuron-nki"%string, "bounded"%string,
          ["trn_nc_matmul_bf16_conformance"%string; "trn_activation_conformance"%string], true) /\
  reg_sdpa_compile_summary reg_v5e reg_sdpa_desc_64x256 =
    Some ("mosaic-tpu"%string, "bounded"%string,
          ["tpu_mxu_bf16_conformance"%string; "tpu_vpu_conformance"%string], true) /\
  reg_sdpa_compile_summary reg_v6e reg_sdpa_desc_64x256 =
    Some ("mosaic-tpu"%string, "bounded"%string,
          ["tpu_mxu_bf16_conformance"%string; "tpu_vpu_conformance"%string], true) /\
  (* Certified Contraction & RowReduce (RmsNorm / OnlineSoftmax) witnesses on Trainium & TPU *)
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyBounded reg_fn_bf16_matmul_mk with
   | Some (_, LrcContraction _) => true | _ => false
   end) = true /\
  (match lower_normalized_to_tile_certified "tpu_v5e"%string TilePolicyBounded reg_fn_bf16_matmul_mk with
   | Some (_, LrcContraction _) => true | _ => false
   end) = true /\
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyBounded reg_fn_rmsnorm with
   | Some (_, LrcRowReduce d) => match rrd_kind d with RrkRmsNorm => true | _ => false end
   | _ => false
   end) = true /\
  (match lower_normalized_to_tile_certified "tpu_v5e"%string TilePolicyBounded reg_fn_online_softmax with
   | Some (_, LrcRowReduce d) => match rrd_kind d with RrkOnlineSoftmax => true | _ => false end
   | _ => false
   end) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (6f) Blocking #2a & Non-blocking #1 regressions:
    - Exact 2D transpose [64 x 64] tiles into four [32 x 32] vector-engine tiles on Trainium
      ([nc_v2]/[nc_v3]) and stays a single [64 x 64] tile on TPU ([tpu_v5e]/[tpu_v6e]).
    - Both OnlineSoftmax and Online SDPA emit vector-engine [TileLutRecip] ([use_ve_recip = true]),
      matching [TrnActRecipVector] with zero scalar-engine [TileLutRecip] statements. *)
Theorem reg_pr6_transpose_tile_cap_and_recip_engine :
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyExact reg_fn_exact_transpose with
   | Some (tp, LrcTranspose _) => reg_collect_exact_transpose_dims (tp_body tp)
   | _ => []
   end) = [(32%nat, 32%nat); (32%nat, 32%nat); (32%nat, 32%nat); (32%nat, 32%nat)] /\
  (match lower_normalized_to_tile_certified "nc_v3"%string TilePolicyExact reg_fn_exact_transpose with
   | Some (tp, LrcTranspose _) => reg_collect_exact_transpose_dims (tp_body tp)
   | _ => []
   end) = [(32%nat, 32%nat); (32%nat, 32%nat); (32%nat, 32%nat); (32%nat, 32%nat)] /\
  (match lower_normalized_to_tile_certified "tpu_v5e"%string TilePolicyExact reg_fn_exact_transpose with
   | Some (tp, LrcTranspose _) => reg_collect_exact_transpose_dims (tp_body tp)
   | _ => []
   end) = [(64%nat, 64%nat)] /\
  (match lower_normalized_to_tile_certified "tpu_v6e"%string TilePolicyExact reg_fn_exact_transpose with
   | Some (tp, LrcTranspose _) => reg_collect_exact_transpose_dims (tp_body tp)
   | _ => []
   end) = [(64%nat, 64%nat)] /\
  (match lower_normalized_to_tile "nc_v2"%string TilePolicyBounded reg_fn_online_softmax with
   | Some tp => reg_stmts_has_ve_recip (tp_body tp) && negb (reg_stmts_has_se_recip (tp_body tp))
   | None => false
   end) = true /\
  (match emit_online_sdpa_tile_program "nc_v2"%string reg_sdpa_desc_64x256 with
   | Some tp => reg_stmts_has_ve_recip (tp_body tp) && negb (reg_stmts_has_se_recip (tp_body tp))
   | None => false
   end) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** (6g) Blocking #1 Non-Vacuity Witness:
    Concrete [2 x 2 x 2] BF16 contraction with [1.0] ([0x3f80 = 16256]) inputs AND a ragged
    multi-K-chunk [2 x 2 x 3] contraction ([tile_k = 2] -> chunks [[(0, 2); (2, 1)]]) proving
    constructively (0 axioms, [Closed under the global context]) that [contraction_chunks_guarded]
    is satisfiable AND [contraction_chunks_mma_error_bound] evaluates to a concrete finite
    nonnegative integer strictly within [mma_maximum bf16_mma_normal_spec]! *)
Definition reg_fn_bf16_matmul_2x2x2 : decoded_function :=
  reg_mk_fn "reg_bf16_matmul_2x2x2"%string
    [(0%nat, reg_1d_buf_ty BFloat16 4);
     (1%nat, reg_1d_buf_ty BFloat16 4);
     (2%nat, reg_1d_buf_ty Binary32 4)]
    (RegionDo (ScalarInstruction 10%nat (reg_idx_const 0) [])
    (RegionDo (ScalarInstruction 11%nat (reg_idx_const 2) [])
    (RegionDo (ScalarInstruction 12%nat (reg_idx_const 1) [])
    (RegionDo (ForInstruction 10%nat 11%nat 12%nat 20%nat [] [] [] []
       (RegionDo (ForInstruction 10%nat 11%nat 12%nat 21%nat [] [] [] []
          (RegionDo (FloatingInstruction 22%nat (FloatConstant Binary32 fp32_pos_zero) [])
          (RegionDo (ForInstruction 10%nat 11%nat 12%nat 23%nat [24%nat] [22%nat] [25%nat] [FloatingType Binary32]
             (RegionDo (ScalarInstruction 26%nat (reg_idx_bin Mul) [20%nat; 11%nat])
             (RegionDo (ScalarInstruction 27%nat (reg_idx_bin Add) [26%nat; 23%nat])
             (RegionDo (LoadInstruction 28%nat 0%nat [27%nat])
             (RegionDo (FloatingInstruction 29%nat (FloatConvert BFloat16 Binary32 NearestEven false) [28%nat])
             (RegionDo (ScalarInstruction 30%nat (reg_idx_bin Mul) [23%nat; 11%nat])
             (RegionDo (ScalarInstruction 31%nat (reg_idx_bin Add) [30%nat; 21%nat])
             (RegionDo (LoadInstruction 32%nat 1%nat [31%nat])
             (RegionDo (FloatingInstruction 33%nat (FloatConvert BFloat16 Binary32 NearestEven false) [32%nat])
             (RegionDo (FloatingInstruction 34%nat (FloatFMA Binary32 NearestEven) [29%nat; 33%nat; 24%nat])
             (RegionEnd YieldExit [34%nat])))))))))))
          (RegionDo (ScalarInstruction 35%nat (reg_idx_bin Mul) [20%nat; 11%nat])
          (RegionDo (ScalarInstruction 36%nat (reg_idx_bin Add) [35%nat; 21%nat])
          (RegionDo (StoreInstruction 2%nat 25%nat [36%nat])
          (RegionEnd YieldExit [])))))))
       (RegionEnd YieldExit [])))
    (RegionEnd ReturnExit []))))).

Definition reg_pr6_contraction_2x2x2_desc : contraction_leaf_desc :=
  mk_contraction_leaf_desc 2%nat 2%nat 2%nat 20%nat 21%nat 23%nat 24%nat
    0%nat 1%nat 2%nat BFloat16 Binary32 false.

Definition reg_pr6_contraction_2x2x3_desc : contraction_leaf_desc :=
  mk_contraction_leaf_desc 2%nat 2%nat 3%nat 20%nat 21%nat 23%nat 24%nat
    0%nat 1%nat 2%nat BFloat16 Binary32 false.

Definition reg_bf16_mma_params_of_len (k : nat) : mma_envelope_parameters.
Proof.
  refine {| mma_inner_dimension := k;
            mma_denominator := 2 ^ 23;
            mma_flush_noise := 2 ^ 140;
            mma_rounding_allowances := (k + 2)%nat |};
    vm_compute; discriminate || reflexivity.
Defined.

Definition reg_bf16_one : Z := 16256.  (* BF16 0x3f80 = +1.0 *)
Definition reg_pr6_hbm_ones : string -> tile_grid := fun _ _ _ => reg_bf16_one.

Theorem reg_pr6_contraction_guard_satisfiable :
  (match lower_normalized_to_tile_certified "nc_v2"%string TilePolicyBounded reg_fn_bf16_matmul_2x2x2 with
   | Some (_, LrcContraction d) =>
       Nat.eqb (cld_m d) 2 && Nat.eqb (cld_n d) 2 && Nat.eqb (cld_k d) 2
   | _ => false
   end) = true /\
  (forall i j, (i < 2)%nat -> (j < 2)%nat ->
     contraction_chunks_guarded reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x2_desc
       reg_pr6_hbm_ones i j (tile_peel_chunks 2%nat 128%nat) = true /\
     contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x2_desc
       reg_pr6_hbm_ones i j (tile_peel_chunks 2%nat 128%nat) =
       113078232365778204394403035523741276453894567866951135299887622514792202240 /\
     0 <= contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x2_desc
            reg_pr6_hbm_ones i j (tile_peel_chunks 2%nat 128%nat) /\
     contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x2_desc
       reg_pr6_hbm_ones i j (tile_peel_chunks 2%nat 128%nat) < mma_maximum bf16_mma_normal_spec /\
     contraction_bf16_exact_ideal reg_pr6_contraction_2x2x2_desc reg_pr6_hbm_ones i j =
       Some (2 * (2 ^ 133 * 2 ^ 133))) /\
  (* Ragged multi-K-chunk witness: K = 3 with tile_k = 2 -> [(0, 2); (2, 1)] *)
  contraction_chunks_guarded reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x3_desc
    reg_pr6_hbm_ones 0%nat 0%nat (tile_peel_chunks 3%nat 2%nat) = true /\
  contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x3_desc
    reg_pr6_hbm_ones 0%nat 0%nat (tile_peel_chunks 3%nat 2%nat) =
    240291276634724531761321848258432918778415478820075157133084248299353931780 /\
  0 <= contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x3_desc
         reg_pr6_hbm_ones 0%nat 0%nat (tile_peel_chunks 3%nat 2%nat) /\
  contraction_chunks_mma_error_bound reg_bf16_mma_params_of_len reg_pr6_contraction_2x2x3_desc
    reg_pr6_hbm_ones 0%nat 0%nat (tile_peel_chunks 3%nat 2%nat) < mma_maximum bf16_mma_normal_spec.
Proof.
  split; [vm_compute; reflexivity | split].
  - intros i j Hi Hj.
    destruct i as [|[|i']]; try lia;
    destruct j as [|[|j']]; try lia;
    repeat split; vm_compute; try reflexivity; discriminate.
  - repeat split; vm_compute; try reflexivity; discriminate.
Qed.

(** Type-checked witnesses linking all newly proved PR 6 exact & bounded refinement theorems. *)
Definition reg_pr6_refinement_theorem_witnesses :=
  (lower_normalized_to_tile_exact_refines,
   lower_normalized_contraction_bounded_refines,
   lower_normalized_row_reduce_bounded_refines,
   hbm_mem_state_budget_rel_of_pointwise,
   online_sdpa_chunked_algebraic_invariance,
   online_sdpa_rescaled_signed_sum_error,
   lower_normalized_online_sdpa_bounded_refines,
   reg_pr6_transpose_tile_cap_and_recip_engine,
   reg_pr6_contraction_guard_satisfiable,
   source_pipeline_exact_tile_slice_refinement,
   source_api_tile_contraction_bounded_refinement,
   source_api_tile_row_reduce_bounded_refinement,
   source_api_tile_sdpa_bounded_refinement).
