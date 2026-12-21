(** * Concrete AST regression, non-vacuity, and negative-control tests for TileSourceBinders.

    Every positive test proves exact binding via [vm_compute; reflexivity] over
    concrete [decoded_function] and [pipeline_program] ASTs. Every negative
    control proves exact rejection ([= None]) via [vm_compute; reflexivity]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.ir Require Import Scalar ScalarOps RuntimeBinding RuntimeTypes StructuredIR
  NormalizedStructured NormalizedDeclarations PipelineProgram
  FloatingBits FloatingValue FloatingMode FloatingCompute FloatingUnary FloatingConversions
  FloatingSoftware FloatingHardware FloatingOps.
From Kcert.Spec.machine Require Import ByteEncoding Memref.
From Kcert.Spec.problem Require Import InputContract.
From Kcert.Analyses.base Require Import ContractArguments.
From Kcert.Analyses.tile Require Import TileScalarDag TileSourceBinders.
Import ListNotations.
Local Open Scope Z_scope.

(** ** Test AST Builder Helpers *)

Definition t_memref (fmt : floating_format) (ext : Z) : runtime_type :=
  FloatingMemrefType fmt (rank_one_constraints (floating_format_storage fmt) ext).

Definition t_return (xs : list structured_instruction) : structured_region :=
  fold_right RegionDo (RegionEnd ReturnExit []) xs.

Definition t_yield0 (xs : list structured_instruction) : structured_region :=
  fold_right RegionDo (RegionEnd YieldExit []) xs.

Definition t_yield1 (xs : list structured_instruction) (y : nat) : structured_region :=
  fold_right RegionDo (RegionEnd YieldExit [y]) xs.

Definition t_load (id v idx : nat) : structured_instruction :=
  LoadInstruction id v [idx].

Definition t_store (v val idx : nat) : structured_instruction :=
  StoreInstruction v val [idx].

Definition t_for (lo hi st iv : nat) (body : structured_region) : structured_instruction :=
  ForInstruction lo hi st iv [] [] [] [] body.

Definition t_fold (lo hi st iv acc init res : nat) (body : structured_region)
    : structured_instruction :=
  ForInstruction lo hi st iv [acc] [init] [res] [FloatingType Binary32] body.

Definition t_ci (id : nat) (z : Z) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Constant z; scalar_operands := [];
       scalar_result := Index; scalar_properties := [] |} [].

Definition t_cf (id : nat) (raw : Z) : structured_instruction :=
  FloatingInstruction id (FloatConstant Binary32 raw) [].

Definition t_idx (id : nat) (op : binary_opcode) (a b : nat) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Binary op; scalar_operands := [Index; Index];
       scalar_result := Index; scalar_properties := [] |} [a; b].

Definition t_cmpi (id : nat) (pred : integer_predicate) (a b : nat) : structured_instruction :=
  ScalarInstruction id
    {| scalar_instruction := Compare pred; scalar_operands := [Index; Index];
       scalar_result := Integer W1; scalar_properties := [] |} [a; b].

Definition t_fp (id : nat) (op : floating_compute_binary_operation) (a b : nat)
    : structured_instruction :=
  FloatingInstruction id (FloatBinary Binary32 NearestEven op) [a; b].

Definition t_fma (id a b c : nat) : structured_instruction :=
  FloatingInstruction id (FloatFMA Binary32 NearestEven) [a; b; c].

Definition t_sqrt (id a : nat) : structured_instruction :=
  FloatingInstruction id (FloatUnary Binary32 NearestEven ComputeSqrt) [a].

Definition t_exp (id a : nat) : structured_instruction :=
  FloatingInstruction id (FloatSoftwareUnary SoftwareFP32ExpApproxV1) [a].

Definition t_cmpf (id : nat) (pred : floating_predicate) (a b : nat) : structured_instruction :=
  FloatingInstruction id (FloatCompare Binary32 pred) [a; b].

Definition t_sel (id k y n : nat) : structured_instruction :=
  FloatingInstruction id (FloatSelect Binary32) [k; y; n].

Definition t_extf (id : nat) (src : floating_format) (a : nat) : structured_instruction :=
  FloatingInstruction id (FloatConvert src Binary32 NearestEven false) [a].

Definition t_truncf (id : nat) (dst : floating_format) (a : nat) : structured_instruction :=
  FloatingInstruction id (FloatConvert Binary32 dst NearestEven false) [a].

Definition make_test_func (sym : string) (params : list (nat * runtime_type))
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

(** ** Positive Test 1: BF16 GEMM (M=64, N=128, K=32, bf16 in/out) *)

Definition fn_bf16_gemm : decoded_function :=
  make_test_func "bf16_gemm"%string
    [(0%nat, t_memref BFloat16 (64 * 32));
     (1%nat, t_memref BFloat16 (32 * 128));
     (2%nat, t_memref BFloat16 (64 * 128))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128; t_ci 14 32;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 14; (* row_a = m * K *)
        t_idx 22 Mul 20 13; (* row_c = m * N *)
        t_for 10 13 11 23 (t_yield0 [
          t_fold 10 14 11 24 25 15 35 (t_yield1 [
            t_idx 26 Add 21 24;
            t_idx 27 Mul 24 13;
            t_idx 28 Add 27 23;
            t_load 29 0 26;
            t_load 30 1 28;
            t_extf 31 BFloat16 29;
            t_extf 32 BFloat16 30;
            t_fp 33 ComputeMultiply 31 32;
            t_fp 34 ComputeAdd 25 33
          ] 34);
          t_truncf 36 BFloat16 35;
          t_idx 37 Add 22 23;
          t_store 2 36 37
        ])
      ])
    ]).

Example test_pos_bf16_gemm :
  match bind_scf_stage fn_bf16_gemm with
  | Some (BoundContraction c) =>
      (bc_batch c, bc_m c, bc_n c, bc_k c,
       bc_lhs_buf c, bc_rhs_buf c, bc_out_buf c,
       bc_lhs_dtype c, bc_rhs_dtype c, bc_out_dtype c,
       bc_lhs_transposed c, bc_rhs_transposed c, bc_uses_fma c)
  | _ => (0, 0, 0, 0, 0%nat, 0%nat, 0%nat, Binary32, Binary32, Binary32, true, true, true)
  end = (1, 64, 128, 32, 0%nat, 1%nat, 2%nat, BFloat16, BFloat16, BFloat16, false, false, false).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 2: Transposed-LHS GEMM (M=64, N=128, K=32, A[k*M + m]) *)

Definition fn_transposed_lhs_gemm : decoded_function :=
  make_test_func "t_lhs_gemm"%string
    [(0%nat, t_memref BFloat16 (32 * 64));
     (1%nat, t_memref BFloat16 (32 * 128));
     (2%nat, t_memref Binary32 (64 * 128))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128; t_ci 14 32;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 22 Mul 20 13; (* row_c = m * N *)
        t_for 10 13 11 23 (t_yield0 [
          t_fold 10 14 11 24 25 15 35 (t_yield1 [
            t_idx 26 Mul 24 12; (* k * M *)
            t_idx 27 Add 26 20; (* k * M + m *)
            t_idx 28 Mul 24 13; (* k * N *)
            t_idx 29 Add 28 23; (* k * N + n *)
            t_load 30 0 27;
            t_load 31 1 29;
            t_extf 32 BFloat16 30;
            t_extf 33 BFloat16 31;
            t_fma 34 32 33 25
          ] 34);
          t_idx 36 Add 22 23;
          t_store 2 35 36
        ])
      ])
    ]).

Example test_pos_transposed_lhs_gemm :
  match bind_scf_stage fn_transposed_lhs_gemm with
  | Some (BoundContraction c) =>
      (bc_m c, bc_n c, bc_k c, bc_lhs_transposed c, bc_rhs_transposed c, bc_uses_fma c)
  | _ => (0, 0, 0, false, true, false)
  end = (64, 128, 32, true, false, true).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 3: Batched GEMM (B=4, M=32, N=64, K=16) *)

Definition fn_batched_gemm : decoded_function :=
  make_test_func "bmm"%string
    [(0%nat, t_memref Binary32 (4 * 32 * 16));
     (1%nat, t_memref Binary32 (4 * 16 * 64));
     (2%nat, t_memref Binary32 (4 * 32 * 64))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 4; t_ci 13 32; t_ci 14 64; t_ci 15 16;
      t_ci 16 (32 * 16); t_ci 17 (16 * 64); t_ci 18 (32 * 64);
      t_cf 19 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 16; (* b * MK *)
        t_idx 22 Mul 20 17; (* b * KN *)
        t_idx 23 Mul 20 18; (* b * MN *)
        t_for 10 13 11 24 (t_yield0 [
          t_idx 25 Mul 24 15;
          t_idx 26 Add 21 25;
          t_idx 27 Mul 24 14;
          t_idx 28 Add 23 27;
          t_for 10 14 11 29 (t_yield0 [
            t_fold 10 15 11 30 31 19 40 (t_yield1 [
              t_idx 32 Add 26 30;
              t_idx 33 Mul 30 14;
              t_idx 34 Add 33 29;
              t_idx 35 Add 22 34;
              t_load 36 0 32;
              t_load 37 1 35;
              t_fp 38 ComputeMultiply 36 37;
              t_fp 39 ComputeAdd 31 38
            ] 39);
            t_idx 41 Add 28 29;
            t_store 2 40 41
          ])
        ])
      ])
    ]).

Example test_pos_batched_gemm :
  match bind_scf_stage fn_batched_gemm with
  | Some (BoundContraction c) =>
      (bc_batch c, bc_n_q_heads c, bc_n_kv_heads c, bc_m c, bc_n c, bc_k c)
  | _ => (0, 0, 0, 0, 0, 0)
  end = (4, 1, 1, 32, 64, 16).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 4: GQA Causal QK Contraction (B=2, NQH=8, NKVH=2, G=4, M=64, N=64, K=32) *)

Definition fp32_scale_eighth : Z := 1040187392. (* 0.125f *)

Definition fn_gqa_causal_qk : decoded_function :=
  make_test_func "gqa_causal_qk"%string
    [(0%nat, t_memref BFloat16 (2 * 8 * 64 * 32));
     (1%nat, t_memref BFloat16 (2 * 2 * 64 * 32));
     (2%nat, t_memref Binary32 (2 * 8 * 64 * 64))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 2; t_ci 13 8; t_ci 14 64; t_ci 15 32; t_ci 16 4;
      t_ci 17 (8 * 64 * 32); t_ci 18 (64 * 32);
      t_ci 19 (2 * 64 * 32); t_ci 20 (8 * 64 * 64); t_ci 21 (64 * 64);
      t_cf 22 fp32_pos_zero;
      t_cf 23 fp32_scale_eighth;
      t_cf 24 fp32_neg_inf;
      t_for 10 12 11 30 (t_yield0 [ (* b < 2 *)
        t_idx 31 Mul 30 17;
        t_idx 32 Mul 30 19;
        t_idx 33 Mul 30 20;
        t_for 10 13 11 34 (t_yield0 [ (* qh < 8 *)
          t_idx 35 DivU 34 16; (* kvh = qh / 4 *)
          t_idx 36 Mul 34 18;
          t_idx 37 Add 31 36;
          t_idx 38 Mul 35 18;
          t_idx 39 Add 32 38;
          t_idx 40 Mul 34 21;
          t_idx 41 Add 33 40;
          t_for 10 14 11 42 (t_yield0 [ (* r < 64 *)
            t_idx 43 Mul 42 15;
            t_idx 44 Add 37 43;
            t_idx 45 Mul 42 14;
            t_idx 46 Add 41 45;
            t_for 10 14 11 47 (t_yield0 [ (* c < 64 *)
              t_idx 48 Mul 47 15;
              t_idx 49 Add 39 48;
              t_fold 10 15 11 50 51 22 60 (t_yield1 [
                t_idx 52 Add 44 50;
                t_idx 53 Add 49 50;
                t_load 54 0 52;
                t_load 55 1 53;
                t_extf 56 BFloat16 54;
                t_extf 57 BFloat16 55;
                t_fma 58 56 57 51
              ] 58);
              t_fp 61 ComputeMultiply 60 23;
              t_cmpi 62 ULe 47 42; (* c <= r *)
              t_sel 63 62 61 24;   (* select (c <= r) scaled -inf *)
              t_idx 64 Add 46 47;
              t_store 2 63 64
            ])
          ])
        ])
      ])
    ]).

Example test_pos_gqa_causal_qk :
  match bind_scf_stage fn_gqa_causal_qk with
  | Some (BoundContraction c) =>
      (bc_batch c, bc_n_q_heads c, bc_n_kv_heads c, bc_group_ratio c,
       bc_m c, bc_n c, bc_k c, bc_rhs_transposed c, bc_mask c)
  | _ => (0, 0, 0, 0, 0, 0, 0, false, CMaskNone)
  end = (2, 8, 2, 4, 64, 64, 32, true, CMaskCausalLower fp32_neg_inf).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 5: RMSNorm (M=128, N=256, 1/sqrt -> UnaryRsqrt idiom) *)

Definition fp32_inv_256 : Z := 998244352. (* 1/256 = 2^-8 *)
Definition fp32_eps_1e6 : Z := 897988541. (* ~1e-6 *)

Definition fn_rmsnorm : decoded_function :=
  make_test_func "rmsnorm"%string
    [(0%nat, t_memref Binary32 (128 * 256));
     (1%nat, t_memref Binary32 256);
     (2%nat, t_memref Binary32 (128 * 256))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 128; t_ci 13 256;
      t_cf 14 fp32_pos_zero; t_cf 15 fp32_pos_one; t_cf 16 fp32_inv_256; t_cf 17 fp32_eps_1e6;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 13;
        t_fold 10 13 11 22 23 14 28 (t_yield1 [
          t_idx 24 Add 21 22;
          t_load 25 0 24;
          t_fp 26 ComputeMultiply 25 25;
          t_fp 27 ComputeAdd 23 26
        ] 27);
        t_fp 29 ComputeMultiply 28 16;
        t_fp 30 ComputeAdd 29 17;
        t_sqrt 31 30;
        t_fp 32 ComputeDivide 15 31; (* 1.0 / sqrt(var) -> UnaryRsqrt *)
        t_for 10 13 11 33 (t_yield0 [
          t_idx 34 Add 21 33;
          t_load 35 0 34;
          t_load 36 1 33;
          t_fp 37 ComputeMultiply 35 32;
          t_fp 38 ComputeMultiply 37 36;
          t_store 2 38 34
        ])
      ])
    ]).

Example test_pos_rmsnorm :
  match bind_scf_stage fn_rmsnorm with
  | Some (BoundRowReduce r) =>
      let comb_is_rsqrt :=
        match brr_combiner r with
        | Some d => match bsd_expr d with SEUnary UnaryRsqrt _ => true | _ => false end
        | None => false
        end in
      (brr_kind r, brr_m r, brr_n r, brr_input_buf r, brr_weight_buf r,
       brr_out_buf r, brr_eps_bits r, comb_is_rsqrt)
  | _ => (RowSoftmax, 0, 0, 0%nat, None, 0%nat, None, false)
  end = (RowNormSumSq, 128, 256, 0%nat, Some 1%nat, 2%nat, Some fp32_eps_1e6, true).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 6: 2-pass Softmax (M=64, N=128) *)

Definition fn_softmax : decoded_function :=
  make_test_func "softmax"%string
    [(0%nat, t_memref Binary32 (64 * 128));
     (1%nat, t_memref Binary32 (64 * 128))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128;
      t_cf 14 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 13;
        t_load 22 0 21; (* x0 = x[row] *)
        t_fold 10 13 11 23 24 22 29 (t_yield1 [
          t_idx 25 Add 21 23;
          t_load 26 0 25;
          t_cmpf 27 FloatOrderedGreater 26 24;
          t_sel 28 27 26 24
        ] 28);
        t_fold 10 13 11 30 31 14 37 (t_yield1 [
          t_idx 32 Add 21 30;
          t_load 33 0 32;
          t_fp 34 ComputeSubtract 33 29;
          t_exp 35 34;
          t_fp 36 ComputeAdd 31 35
        ] 36);
        t_for 10 13 11 38 (t_yield0 [
          t_idx 39 Add 21 38;
          t_load 40 0 39;
          t_fp 41 ComputeSubtract 40 29;
          t_exp 42 41;
          t_fp 43 ComputeDivide 42 37;
          t_store 1 43 39
        ])
      ])
    ]).

Example test_pos_softmax :
  match bind_scf_stage fn_softmax with
  | Some (BoundRowReduce r) =>
      (brr_kind r, brr_m r, brr_n r, brr_input_buf r, brr_out_buf r)
  | _ => (RowNormSum, 0, 0, 0%nat, 0%nat)
  end = (RowSoftmax, 64, 128, 0%nat, 1%nat).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 7: SiLU (1D elementwise, x / (1 + exp(-x)) -> UnarySilu) *)

Definition fn_silu : decoded_function :=
  make_test_func "silu"%string
    [(0%nat, t_memref Binary32 1024);
     (1%nat, t_memref Binary32 1024)]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 1024;
      t_cf 13 fp32_pos_zero; t_cf 14 fp32_pos_one;
      t_for 10 12 11 20 (t_yield0 [
        t_load 21 0 20;
        t_fp 22 ComputeSubtract 13 21; (* -x *)
        t_exp 23 22;                   (* exp(-x) *)
        t_fp 24 ComputeAdd 14 23;      (* 1 + exp(-x) *)
        t_fp 25 ComputeDivide 21 24;   (* x / (1 + exp(-x)) -> UnarySilu *)
        t_store 1 25 20
      ])
    ]).

Example test_pos_silu :
  match bind_scf_stage fn_silu with
  | Some (BoundElementwiseDag e) =>
      match bed_stores e with
      | [st] =>
          let is_silu := match bsd_expr (bes_expr st) with SEUnary UnarySilu _ => true | _ => false end in
          (bed_is_2d e, bed_m e, bed_n e, bes_out_buf st, bed_read_bufs e, is_silu)
      | _ => (true, 0, 0, 0%nat, [], false)
      end
  | _ => (true, 0, 0, 0%nat, [], false)
  end = (false, 1, 1024, 1%nat, [0%nat], true).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 8: Split-half RoPE (M=64, H=32, D=64, 2 disjoint half-stores to same buf) *)

Definition fn_rope : decoded_function :=
  make_test_func "rope"%string
    [(0%nat, t_memref Binary32 (64 * 64));
     (1%nat, t_memref Binary32 (64 * 32));
     (2%nat, t_memref Binary32 (64 * 32));
     (3%nat, t_memref Binary32 (64 * 64))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 32;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 12; (* r * 64 *)
        t_idx 22 Mul 20 13; (* r * 32 *)
        t_for 10 13 11 23 (t_yield0 [
          t_idx 24 Add 21 23; (* r * 64 + j *)
          t_idx 25 Add 24 13; (* r * 64 + (32 + j) *)
          t_idx 26 Add 22 23; (* r * 32 + j *)
          t_load 27 0 24; (* x_lo *)
          t_load 28 0 25; (* x_hi *)
          t_load 29 1 26; (* cos *)
          t_load 30 2 26; (* sin *)
          t_fp 31 ComputeMultiply 27 29;
          t_fp 32 ComputeMultiply 28 30;
          t_fp 33 ComputeSubtract 31 32; (* x_lo*cos - x_hi*sin *)
          t_fp 34 ComputeMultiply 27 30;
          t_fp 35 ComputeMultiply 28 29;
          t_fp 36 ComputeAdd 34 35;      (* x_lo*sin + x_hi*cos *)
          t_store 3 33 24;
          t_store 3 36 25
        ])
      ])
    ]).

Example test_pos_rope :
  match bind_scf_stage fn_rope with
  | Some (BoundElementwiseDag e) =>
      (bed_is_2d e, bed_split_half e, bed_m e, bed_n e,
       List.length (bed_stores e), map bes_addr (bed_stores e))
  | _ => (false, false, 0, 0, 0%nat, [])
  end = (true, true, 64, 32, 2%nat, [EwAddrSplitLo 32; EwAddrSplitHi 32]).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 9: 3-Output AdamW (M=64, N=128, reads p,g,m,v, writes p_out,m_out,v_out) *)

Definition fn_adamw : decoded_function :=
  make_test_func "adamw"%string
    [(0%nat, t_memref Binary32 (64 * 128));  (* p *)
     (1%nat, t_memref Binary32 (64 * 128));  (* g *)
     (2%nat, t_memref Binary32 (64 * 128));  (* m *)
     (3%nat, t_memref Binary32 (64 * 128));  (* v *)
     (4%nat, t_memref Binary32 (64 * 128));  (* p_out *)
     (5%nat, t_memref Binary32 (64 * 128));  (* m_out *)
     (6%nat, t_memref Binary32 (64 * 128));  (* v_out *)
     (7%nat, FloatingType Binary32);         (* lr *)
     (8%nat, FloatingType Binary32);         (* b1 *)
     (9%nat, FloatingType Binary32)]         (* b2 *)
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128;
      t_cf 14 fp32_pos_one; t_cf 15 fp32_eps_1e6;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 13;
        t_for 10 13 11 22 (t_yield0 [
          t_idx 23 Add 21 22;
          t_load 24 0 23; (* p *)
          t_load 25 1 23; (* g *)
          t_load 26 2 23; (* m *)
          t_load 27 3 23; (* v *)
          t_fp 28 ComputeSubtract 14 8; (* 1 - b1 *)
          t_fp 29 ComputeMultiply 8 26;
          t_fp 30 ComputeMultiply 28 25;
          t_fp 31 ComputeAdd 29 30;      (* m_new *)
          t_fp 32 ComputeSubtract 14 9;  (* 1 - b2 *)
          t_fp 33 ComputeMultiply 25 25; (* g^2 *)
          t_fp 34 ComputeMultiply 9 27;
          t_fp 35 ComputeMultiply 32 33;
          t_fp 36 ComputeAdd 34 35;      (* v_new *)
          t_fp 37 ComputeAdd 36 15;
          t_sqrt 38 37;
          t_fp 39 ComputeDivide 31 38;
          t_fp 40 ComputeMultiply 7 39;
          t_fp 41 ComputeSubtract 24 40; (* p_new *)
          t_store 4 41 23;
          t_store 5 31 23;
          t_store 6 36 23
        ])
      ])
    ]).

Example test_pos_adamw :
  match bind_scf_stage fn_adamw with
  | Some (BoundElementwiseDag e) =>
      (bed_is_2d e, bed_m e, bed_n e, map bes_out_buf (bed_stores e))
  | _ => (false, 0, 0, [])
  end = (true, 64, 128, [4%nat; 5%nat; 6%nat]).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 10: Mamba Affine Scan (D=32, S=4, L=128, h' = exp(delta*A)*h + delta*B*u) *)

Definition fn_mamba_scan : decoded_function :=
  make_test_func "mamba_scan"%string
    [(0%nat, t_memref Binary32 (32 * 128)); (* delta *)
     (1%nat, t_memref Binary32 (32 * 128)); (* u *)
     (2%nat, t_memref Binary32 (32 * 4));   (* A *)
     (3%nat, t_memref Binary32 (4 * 128));  (* B *)
     (4%nat, t_memref Binary32 (4 * 128));  (* C *)
     (5%nat, t_memref Binary32 (32 * 128))] (* y *)
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 32; t_ci 13 4; t_ci 14 128;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [ (* d < 32 *)
        t_idx 21 Mul 20 14; (* d * L *)
        t_idx 22 Mul 20 13; (* d * S *)
        t_for 10 13 11 23 (t_yield0 [ (* s < 4 *)
          t_idx 24 Add 22 23; (* d * S + s *)
          t_idx 25 Mul 23 14; (* s * L *)
          t_load 26 2 24; (* A[d, s] *)
          t_fold 10 14 11 27 28 15 45 (t_yield1 [
            t_idx 29 Add 21 27; (* d * L + t *)
            t_idx 30 Add 25 27; (* s * L + t *)
            t_load 31 0 29; (* delta[d, t] *)
            t_load 32 1 29; (* u[d, t] *)
            t_load 33 3 30; (* B[s, t] *)
            t_load 34 4 30; (* C[s, t] *)
            t_fp 35 ComputeMultiply 31 26; (* delta * A *)
            t_exp 36 35;                   (* dA = exp(delta * A) *)
            t_fp 37 ComputeMultiply 31 33; (* delta * B *)
            t_fp 38 ComputeMultiply 37 32; (* dBu = delta * B * u *)
            t_fp 39 ComputeMultiply 36 28; (* dA * h *)
            t_fp 40 ComputeAdd 39 38;      (* h' = dA * h + dBu *)
            t_load 41 5 29;     (* y_old *)
            t_fp 42 ComputeMultiply 40 34; (* h' * C *)
            t_fp 43 ComputeAdd 41 42;      (* y_new *)
            t_store 5 43 29
          ] 40)
        ])
      ])
    ]).

Example test_pos_mamba_scan :
  match bind_scf_stage fn_mamba_scan with
  | Some (BoundAffineScan s) =>
      (bas_batch s, bas_d s, bas_seq_len s, bas_state_dim s,
       bas_accumulates_out s, bas_out_buf s,
       scalar_expr_uses_carry (bas_carry_id s) (bsd_expr (bas_a_expr s)),
       scalar_expr_uses_carry (bas_carry_id s) (bsd_expr (bas_b_expr s)))
  | _ => (0, 0, 0, 0, false, 0%nat, true, true)
  end = (1, 32, 128, 4, true, 5%nat, false, false).
Proof. vm_compute; reflexivity. Qed.

(** ** Positive Test 11: 3-Stage [[add; rmsnorm; gemm]] Pipeline Slice *)

Definition fn_pipe_add : decoded_function :=
  make_test_func "stage_add"%string
    [(0%nat, t_memref Binary32 (128 * 256));
     (1%nat, t_memref Binary32 (128 * 256));
     (2%nat, t_memref Binary32 (128 * 256))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 (128 * 256);
      t_for 10 12 11 20 (t_yield0 [
        t_load 21 0 20;
        t_load 22 1 20;
        t_fp 23 ComputeAdd 21 22;
        t_store 2 23 20
      ])
    ]).

Definition fn_pipe_gemm : decoded_function :=
  make_test_func "stage_gemm"%string
    [(0%nat, t_memref Binary32 (128 * 256));
     (1%nat, t_memref Binary32 (256 * 64));
     (2%nat, t_memref Binary32 (128 * 64))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 128; t_ci 13 64; t_ci 14 256;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 14;
        t_idx 22 Mul 20 13;
        t_for 10 13 11 23 (t_yield0 [
          t_fold 10 14 11 24 25 15 33 (t_yield1 [
            t_idx 26 Add 21 24;
            t_idx 27 Mul 24 13;
            t_idx 28 Add 27 23;
            t_load 29 0 26;
            t_load 30 1 28;
            t_fp 31 ComputeMultiply 29 30;
            t_fp 32 ComputeAdd 25 31
          ] 32);
          t_idx 34 Add 22 23;
          t_store 2 33 34
        ])
      ])
    ]).

Definition pub_buf_req (p : nat) (r w : bool) : buffer_requirement :=
  {| buffer_argument := p; buffer_alignment := 16;
     buffer_readable := r; buffer_writable := w; buffer_initialized := [] |}.

Definition prog_add_rms_gemm : pipeline_program :=
  {| pp_public_arity := 5%nat;
     pp_buffers := [
       PublicBuffer 0%nat Store32 (128 * 256);   (* buf 0: x0 *)
       PublicBuffer 1%nat Store32 (128 * 256);   (* buf 1: x1 *)
       PublicBuffer 2%nat Store32 256;           (* buf 2: w *)
       PublicBuffer 3%nat Store32 (256 * 64);    (* buf 3: B *)
       PublicBuffer 4%nat Store32 (128 * 64);    (* buf 4: out *)
       InternalAlloc 0%nat Store32 (128 * 256);  (* buf 5: t_res *)
       InternalAlloc 1%nat Store32 (128 * 256)   (* buf 6: t_norm *)
     ];
     pp_public_buffers := [
       pub_buf_req 0%nat true false;
       pub_buf_req 1%nat true false;
       pub_buf_req 2%nat true false;
       pub_buf_req 3%nat true false;
       pub_buf_req 4%nat false true
     ];
     pp_scalars := [];
     pp_separations := [(0%nat, 4%nat); (1%nat, 4%nat); (2%nat, 4%nat); (3%nat, 4%nat)];
     pp_stages := [
       {| psc_id := "s_add"%string; psc_symbol := "stage_add"%string;
          psc_args := [StageBufferArg 0%nat; StageBufferArg 1%nat; StageBufferArg 5%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_rms"%string; psc_symbol := "rmsnorm"%string;
          psc_args := [StageBufferArg 5%nat; StageBufferArg 2%nat; StageBufferArg 6%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |};
       {| psc_id := "s_gemm"%string; psc_symbol := "stage_gemm"%string;
          psc_args := [StageBufferArg 6%nat; StageBufferArg 3%nat; StageBufferArg 4%nat];
          psc_reads := [0%nat; 1%nat]; psc_writes := [2%nat] |}
     ] |}.

Example test_pos_pipeline_add_rmsnorm_gemm :
  match bind_scf_pipeline_slice prog_add_rms_gemm [fn_pipe_add; fn_rmsnorm; fn_pipe_gemm] [0%nat; 1%nat; 2%nat] with
  | Some stages =>
      let kinds := map (fun s => match bps_bound s with
        | BoundElementwiseDag _ => 1%nat | BoundRowReduce _ => 2%nat
        | BoundContraction _ => 3%nat | BoundAffineScan _ => 4%nat end) stages in
      let edges := map (fun e => (pbe_producer_stage e, pbe_consumer_stage e, pbe_buffer_id e, pbe_is_internal e))
                       (slice_edges stages) in
      (kinds, edges)
  | None => ([], [])
  end = ([1%nat; 2%nat; 3%nat], [(0%nat, 1%nat, 5%nat, true); (1%nat, 2%nat, 6%nat, true)]).
Proof. vm_compute; reflexivity. Qed.

(** ** Negative Controls (ALL must return [None]) *)

(** Negative 1: Bogus [c[i,j] = a[i,k]*a[i,k] + b[k,j]] (the exact bug that fooled [has_op]!) *)
Definition fn_neg_bogus_gemm : decoded_function :=
  make_test_func "bogus_gemm"%string
    [(0%nat, t_memref Binary32 (64 * 32));
     (1%nat, t_memref Binary32 (32 * 128));
     (2%nat, t_memref Binary32 (64 * 128))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128; t_ci 14 32;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 14;
        t_idx 22 Mul 20 13;
        t_for 10 13 11 23 (t_yield0 [
          t_fold 10 14 11 24 25 15 33 (t_yield1 [
            t_idx 26 Add 21 24;
            t_idx 27 Mul 24 13;
            t_idx 28 Add 27 23;
            t_load 29 0 26;
            t_load 30 1 28;
            t_fp 31 ComputeMultiply 29 29; (* BUG: a[i,k] * a[i,k] *)
            t_fp 32 ComputeAdd 31 30       (* BUG: + b[k,j], ignores acc! *)
          ] 32);
          t_idx 34 Add 22 23;
          t_store 2 33 34
        ])
      ])
    ]).

Example test_neg_bogus_gemm : bind_scf_stage fn_neg_bogus_gemm = None.
Proof. vm_compute; reflexivity. Qed.

(** Negative 2: Swapped index [a[k*K + m]] without transpose loop bounds matching (M=64 != K=32) *)
Definition fn_neg_swapped_idx : decoded_function :=
  make_test_func "swapped_idx"%string
    [(0%nat, t_memref Binary32 (64 * 32));
     (1%nat, t_memref Binary32 (32 * 128));
     (2%nat, t_memref Binary32 (64 * 128))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64; t_ci 13 128; t_ci 14 32;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 22 Mul 20 13;
        t_for 10 13 11 23 (t_yield0 [
          t_fold 10 14 11 24 25 15 33 (t_yield1 [
            t_idx 26 Mul 24 14; (* BUG: k * K instead of k * M! *)
            t_idx 27 Add 26 20; (* k * K + m *)
            t_idx 28 Mul 24 13;
            t_idx 29 Add 28 23;
            t_load 30 0 27;
            t_load 31 1 29;
            t_fma 32 30 31 25
          ] 32);
          t_idx 34 Add 22 23;
          t_store 2 33 34
        ])
      ])
    ]).

Example test_neg_swapped_idx : bind_scf_stage fn_neg_swapped_idx = None.
Proof. vm_compute; reflexivity. Qed.

(** Negative 3: In-place aliasing output = LHS in GEMM *)
Definition fn_neg_inplace_gemm : decoded_function :=
  make_test_func "inplace_gemm"%string
    [(0%nat, t_memref Binary32 (64 * 64));
     (1%nat, t_memref Binary32 (64 * 64))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 64;
      t_cf 15 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 12;
        t_for 10 12 11 23 (t_yield0 [
          t_fold 10 12 11 24 25 15 33 (t_yield1 [
            t_idx 26 Add 21 24;
            t_idx 27 Mul 24 12;
            t_idx 28 Add 27 23;
            t_load 29 0 26;
            t_load 30 1 28;
            t_fma 31 29 30 25
          ] 31);
          t_idx 34 Add 21 23;
          t_store 0 33 34 (* BUG: stores back into LHS buf 0! *)
        ])
      ])
    ]).

Example test_neg_inplace_gemm : bind_scf_stage fn_neg_inplace_gemm = None.
Proof. vm_compute; reflexivity. Qed.

(** Negative 4: Overlapping duplicate stores in [BoundElementwiseDag] *)
Definition fn_neg_dup_stores : decoded_function :=
  make_test_func "dup_stores"%string
    [(0%nat, t_memref Binary32 256);
     (1%nat, t_memref Binary32 256)]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 256;
      t_for 10 12 11 20 (t_yield0 [
        t_load 21 0 20;
        t_fp 22 ComputeAdd 21 21;
        t_store 1 21 20;
        t_store 1 22 20 (* BUG: overlapping duplicate store to buf 1[i]! *)
      ])
    ]).

Example test_neg_dup_stores : bind_scf_stage fn_neg_dup_stores = None.
Proof. vm_compute; reflexivity. Qed.

(** Negative 5: Non-unit [step = 2] loop *)
Definition fn_neg_step2 : decoded_function :=
  make_test_func "step2_loop"%string
    [(0%nat, t_memref Binary32 256);
     (1%nat, t_memref Binary32 256)]
    (t_return [
      t_ci 10 0; t_ci 11 2; t_ci 12 256; (* BUG: step = 2 *)
      t_for 10 12 11 20 (t_yield0 [
        t_load 21 0 20;
        t_store 1 21 20
      ])
    ]).

Example test_neg_step2 : bind_scf_stage fn_neg_step2 = None.
Proof. vm_compute; reflexivity. Qed.

(** Negative 6: Non-affine (quadratic) recurrence [h' = h * h + b] in scan *)
Definition fn_neg_nonlinear_scan : decoded_function :=
  make_test_func "nonlinear_scan"%string
    [(0%nat, t_memref Binary32 (16 * 32));
     (1%nat, t_memref Binary32 (16 * 32))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 16; t_ci 13 32;
      t_cf 14 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 13;
        t_fold 10 13 11 22 23 14 29 (t_yield1 [
          t_idx 24 Add 21 22;
          t_load 25 0 24;
          t_fp 26 ComputeMultiply 23 23; (* BUG: h * h is NOT affine in h! *)
          t_fp 27 ComputeAdd 26 25;
          t_store 1 27 24
        ] 27)
      ])
    ]).

Example test_neg_nonlinear_scan : bind_scf_stage fn_neg_nonlinear_scan = None.
Proof. vm_compute; reflexivity. Qed.

(** ** Additional Coverage: FP8 E4M3FN GEMM, Flattened 2-loop GQA, and Algebraic Idioms *)

Definition fn_fp8_gemm : decoded_function :=
  make_test_func "fp8_gemm"%string
    [(0%nat, t_memref Float8E4M3FN (32 * 64));
     (1%nat, t_memref Float8E4M3FN (64 * 32));
     (2%nat, t_memref Binary32 (32 * 32))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 32; t_ci 13 64;
      t_cf 14 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [
        t_idx 21 Mul 20 13;
        t_idx 22 Mul 20 12;
        t_for 10 12 11 23 (t_yield0 [
          t_fold 10 13 11 24 25 14 33 (t_yield1 [
            t_idx 26 Add 21 24;
            t_idx 27 Mul 24 12;
            t_idx 28 Add 27 23;
            t_load 29 0 26;
            t_load 30 1 28;
            t_extf 31 Float8E4M3FN 29;
            t_extf 32 Float8E4M3FN 30;
            t_fma 34 31 32 25
          ] 34);
          t_idx 35 Add 22 23;
          t_store 2 33 35
        ])
      ])
    ]).

Example test_pos_fp8_gemm :
  match bind_scf_stage fn_fp8_gemm with
  | Some (BoundContraction c) =>
      (bc_m c, bc_n c, bc_k c, bc_lhs_dtype c, bc_rhs_dtype c, bc_out_dtype c)
  | _ => (0, 0, 0, Binary32, Binary32, Binary32)
  end = (32, 32, 64, Float8E4M3FN, Float8E4M3FN, Binary32).
Proof. vm_compute; reflexivity. Qed.

Definition fn_flat_gqa_qk : decoded_function :=
  make_test_func "flat_gqa_qk"%string
    [(0%nat, t_memref Binary32 (8 * 16 * 32)); (* 8 q_heads, M=16, K=32 *)
     (1%nat, t_memref Binary32 (2 * 16 * 32)); (* 2 kv_heads, N=16, K=32 *)
     (2%nat, t_memref Binary32 (8 * 16 * 16))]
    (t_return [
      t_ci 10 0; t_ci 11 1; t_ci 12 (8 * 16); t_ci 13 16; t_ci 14 32; t_ci 15 4; t_ci 16 (16 * 32);
      t_cf 17 fp32_pos_zero;
      t_for 10 12 11 20 (t_yield0 [ (* r < 128 *)
        t_idx 21 DivU 20 13; (* qh = r / 16 *)
        t_idx 22 DivU 21 15; (* kvh = qh / 4 *)
        t_idx 23 Mul 22 16;  (* kvh * (16*32) *)
        t_idx 24 Mul 20 14;  (* r * 32 *)
        t_idx 25 Mul 20 13;  (* r * 16 *)
        t_for 10 13 11 26 (t_yield0 [ (* c < 16 *)
          t_idx 27 Mul 26 14; (* c * 32 *)
          t_idx 28 Add 23 27; (* kvh * 512 + c * 32 *)
          t_fold 10 14 11 29 30 17 36 (t_yield1 [
            t_idx 31 Add 24 29;
            t_idx 32 Add 28 29;
            t_load 33 0 31;
            t_load 34 1 32;
            t_fma 35 33 34 30
          ] 35);
          t_idx 37 Add 25 26;
          t_store 2 36 37
        ])
      ])
    ]).

Example test_pos_flat_gqa_qk :
  match bind_scf_stage fn_flat_gqa_qk with
  | Some (BoundContraction c) =>
      (bc_n_q_heads c, bc_n_kv_heads c, bc_group_ratio c, bc_m c, bc_n c, bc_k c, bc_rhs_transposed c)
  | _ => (0, 0, 0, 0, 0, 0, false)
  end = (8, 2, 4, 16, 16, 32, true).
Proof. vm_compute; reflexivity. Qed.

Example test_algebraic_idioms :
  let x := SELoad 0%nat Binary32 (IdxVar 0%nat) in
  let silu_mul :=
    SEBinary BinMul x
      (SEBinary BinDiv (SEConstF Binary32 fp32_pos_one)
        (SEBinary BinAdd (SEConstF Binary32 fp32_pos_one)
          (SEUnary UnaryExp (SEBinary BinSub (SEConstF Binary32 fp32_pos_zero) x)))) in
  let recip_e := SEBinary BinDiv (SEConstF Binary32 fp32_pos_one) x in
  let exp_sc := SEUnary UnaryExp (SEBinary BinMul (SEConstF Binary32 fp32_scale_eighth) x) in
  (normalize_scalar_expr silu_mul,
   normalize_scalar_expr recip_e,
   normalize_scalar_expr exp_sc) =
  (SEUnary UnarySilu x,
   SEUnary UnaryRecip x,
   SEUnary (UnaryExpScaled fp32_scale_eighth) x).
Proof. vm_compute; reflexivity. Qed.

(** ** Closedness Audit (zero axioms, zero Admitted) *)
Print Assumptions index_expr_to_affine_sound.
Print Assumptions split_half_disjoint_sound.
Print Assumptions scalar_expr_uses_carry_sound.
Print Assumptions normalize_scalar_expr_preserves_reads.
Print Assumptions bind_contraction_sound.
Print Assumptions bind_row_reduce_sound.
Print Assumptions bind_elementwise_dag_sound.
Print Assumptions bind_affine_scan_sound.
Print Assumptions bind_scf_stage_sound.
Print Assumptions bind_scf_pipeline_slice_sound.
