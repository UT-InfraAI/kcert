(** * Derived Compute-Fusion Proofs for Trainium NKIBench Passes 1--4.

    All theorems in this module are derived purely over [ZArith] and [QArith]
    without Reals axioms, custom axioms, or admitted proofs
    (100% [Closed under the global context]):
    - Pass 1 ([TrnGemmScheduleGeneralization] -- [matmul], [transpose_matmul],
      [bmm], [rmsnorm_matmul]):
      - 8-bank pre-transposed GEMM lifecycle with SBUF-resident B-strip and
        0 transpose banks ([trn_gemm_8bank_pretransposed_ok],
        [trn_gemm_8bank_pretransposed_valid_on_trn2])
      - Pre-transposed systolic dot equivalence without [nc_transpose]
        ([trn_pretransposed_dot_eq])
      - Static N-tail peeling for [transpose_matmul] ([N = 10944 = 10*1024 + 512 + 192])
        ([trn_transpose_matmul_10944_peel_decomp],
         [trn_transpose_matmul_10944_peel_valid_complete_disjoint])
      - Batch-slice HBM disjointness for [bmm] ([trn_bmm_batch_slice_disjoint],
        [trn_bmm_3d_index_disjoint])
      - [rmsnorm_matmul] ([b = 0]) specialization of [rsqrt] domain discharge
        and end-to-end error envelope ([trn_rmsnorm_matmul_denom_in_trn1_rsqrt_domain],
        [trn_rmsnorm_matmul_error_envelope])
    - Pass 2 ([TrnGemmEpilogueNormFusion] -- [matmul_add_rmsnorm]):
      - Zero-spill 2x2 GEMM + SBUF [H = AB + C] + [activation_reduce(square)] +
        [rsqrt] + scale lifecycle ([trn_matmul_add_rmsnorm_lifecycle_ok],
        [trn_matmul_add_rmsnorm_valid_on_trn2])
      - Zero-premise [TrnActRsqrt] domain discharge and composed error envelope
        ([trn_matmul_add_rmsnorm_denom_in_trn1_rsqrt_domain],
         [trn_matmul_add_rmsnorm_error_envelope])
    - Pass 3 ([TrnDualProjSwiGluFusion] -- [swiglu]):
      - Zero-spill dual-projection SwiGLU 7-bank PSUM lifecycle
        ([trn_swiglu_dual_proj_lifecycle_ok], [trn_swiglu_dual_proj_valid_on_trn2])
      - [TrnActSilu] domain discharge ([|g| <= 16]), bilinear product [QArith]
        error bound, and composed SwiGLU error envelope
        ([trn_silu_in_trn1_domain], [trn_bilinear_mul_error_bound],
         [trn_swiglu_error_envelope])
    - Pass 4 ([TrnLowRankLoraFusion] -- [lora]):
      - Zero-spill LoRA [H = XA] + fused [H^T @ B + X^T @ W] PSUM lifecycle
        ([trn_lora_fused_lifecycle_ok], [trn_lora_fused_valid_on_trn2])
      - Exact algebraic linearity [(XW) + (XA)B = X(W + AB)] and intermediate
        BF16 quantization error envelope ([trn_lora_exact_linearity],
        [trn_lora_error_envelope])
    - Negative controls rejecting colliding SBUF B-strip/A-block allocations,
      colliding undrained PSUM bank overwrites, and out-of-domain SiLU inputs. *)

From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope MmaBFloatNumerics
  TrnScratchpad TrnTileLifecycle TrnTensorEngine TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnLayoutAndPaddingTheory TrnDomainDischargeTheory
  Trn2ExtensionsTheory TrnPerfLifecycleTheory TrnFusedNumericsTheory.
Import ListNotations.

Local Lemma Qmult_le_compat_l : forall x y z : Q,
  (x <= y -> 0 <= z -> z * x <= z * y)%Q.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Local Lemma Qabs_inject_Z : forall z : Z,
  (Qabs (inject_Z z) == inject_Z (Z.abs z))%Q.
Proof.
  intro z.
  destruct (Z.le_gt_cases 0 z) as [Hz|Hz].
  - rewrite Z.abs_eq by lia.
    apply Qabs_pos. change 0%Q with (inject_Z 0). rewrite <- Zle_Qle. exact Hz.
  - rewrite Z.abs_neq by lia.
    rewrite Qabs_neg.
    + rewrite inject_Z_opp. reflexivity.
    + change 0%Q with (inject_Z 0). rewrite <- Zle_Qle. lia.
Qed.

(** Reusable [Q] dot-product perturbation bound for composing upstream error
    and BF16 quantization error across a contraction axis. *)
Lemma trn_q_dot_perturbation_bound :
  forall eps_in u_bf16 eta_bf16 x_hw x_ref x_bf16 ws,
    (0 <= eps_in)%Q ->
    (0 <= u_bf16)%Q ->
    length x_hw = length x_ref ->
    length x_bf16 = length x_ref ->
    length ws = length x_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_in)%Q) (combine x_hw x_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine x_bf16 x_hw) ->
    (Qabs (q_dot x_bf16 ws - q_dot x_ref ws) <=
      q_abs_weighted_sum ws (q_fused_input_err_terms eps_in u_bf16 eta_bf16 x_ref))%Q.
Proof.
  intros eps_in u_bf16 eta_bf16 x_hw.
  induction x_hw as [|xh xh' IH];
    intros [|xr xr'] [|xb xb'] [|w ws'] Heps Hu Hlh Hlb Hlw Hin Hbf;
    cbn [length combine q_dot q_abs_weighted_sum q_fused_input_err_terms] in *; try discriminate.
  inversion Hin as [|? ? Hin_hd Hin_tl]; subst.
    inversion Hbf as [|? ? Hbf_hd Hbf_tl]; subst.
    cbn [fst snd] in Hin_hd, Hbf_hd.
    pose proof (trn_bf16_output_round_error xh xr xb eps_in u_bf16 eta_bf16
                  Heps Hu Hin_hd Hbf_hd) as Hstep.
    pose proof (IH xr' xb' ws' Heps Hu ltac:(lia) ltac:(lia) ltac:(lia) Hin_tl Hbf_tl) as Hrec.
    assert (Hsplit :
      ((xb * w + q_dot xb' ws') - (xr * w + q_dot xr' ws') ==
       (xb - xr) * w + (q_dot xb' ws' - q_dot xr' ws'))%Q) by ring.
    rewrite Hsplit.
    pose proof (Qabs_triangle ((xb - xr) * w) (q_dot xb' ws' - q_dot xr' ws')) as Htri.
    rewrite Qabs_Qmult in Htri.
    assert (Hw : (0 <= Qabs w)%Q) by apply Qabs_nonneg.
    assert (Hmul : (Qabs w * Qabs (xb - xr) <=
                    Qabs w * ((1 + u_bf16) * eps_in + u_bf16 * Qabs xr + eta_bf16))%Q).
    { apply Qmult_le_compat_l; [exact Hstep | exact Hw]. }
    assert (Hcomm : (Qabs (xb - xr) * Qabs w == Qabs w * Qabs (xb - xr))%Q) by ring.
    lra.
Qed.

(** ** Pass 1: [TrnGemmScheduleGeneralization] ([matmul], [transpose_matmul], [bmm], [rmsnorm_matmul]) *)

Section Pass1GemmScheduleGeneralization.
Open Scope Z_scope.

(** *** 1a. B-strip SBUF residency & 8-bank pre-transposed GEMM lifecycle *)

(** SBUF layout for 2x4 pre-transposed GEMM (all 8 PSUM banks 0..7 used for
    accumulation, 0 transpose banks):
    - Persistent B-strip in SBUF: 4 N-tiles x 2 K-stages x 128x512 BF16
      (1024B/part each) occupying [0, 8192).
    - Stage 0 pre-transposed A-block: 2 M-tiles x 128x128 BF16 (256B/part each)
      occupying [8192, 8704).
    - Stage 1 pre-transposed A-block: 2 M-tiles x 128x128 BF16 (256B/part each)
      occupying [8704, 9216).
    - Output drain buffer [c_sbuf]: 8 tiles x 128x512 BF16 (8192B/part)
      occupying [9216, 17408). *)
Definition gemm8b_b_k0_0   : trn_sbuf_rect := trn_full_part_rect 0 1024.
Definition gemm8b_b_k0_1   : trn_sbuf_rect := trn_full_part_rect 1024 1024.
Definition gemm8b_b_k0_2   : trn_sbuf_rect := trn_full_part_rect 2048 1024.
Definition gemm8b_b_k0_3   : trn_sbuf_rect := trn_full_part_rect 3072 1024.
Definition gemm8b_b_k1_0   : trn_sbuf_rect := trn_full_part_rect 4096 1024.
Definition gemm8b_b_k1_1   : trn_sbuf_rect := trn_full_part_rect 5120 1024.
Definition gemm8b_b_k1_2   : trn_sbuf_rect := trn_full_part_rect 6144 1024.
Definition gemm8b_b_k1_3   : trn_sbuf_rect := trn_full_part_rect 7168 1024.
Definition gemm8b_a_s0_0   : trn_sbuf_rect := trn_full_part_rect 8192 256.
Definition gemm8b_a_s0_1   : trn_sbuf_rect := trn_full_part_rect 8448 256.
Definition gemm8b_a_s1_0   : trn_sbuf_rect := trn_full_part_rect 8704 256.
Definition gemm8b_a_s1_1   : trn_sbuf_rect := trn_full_part_rect 8960 256.
Definition gemm8b_c_sbuf   : trn_sbuf_rect := trn_full_part_rect 9216 8192.

Definition trn_gemm_8bank_k0_ops : list trn_lifecycle_op :=
  [ OpPsumOverwrite 0; OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3;
    OpPsumOverwrite 4; OpPsumOverwrite 5; OpPsumOverwrite 6; OpPsumOverwrite 7 ].

Definition trn_gemm_8bank_kstep_ops : list trn_lifecycle_op :=
  [ OpPsumAccum 0; OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3;
    OpPsumAccum 4; OpPsumAccum 5; OpPsumAccum 6; OpPsumAccum 7 ].

Definition trn_gemm_8bank_pretransposed_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  gemm8b_b_k0_0 true;
    OpSbufAlloc 1%nat  gemm8b_b_k0_1 true;
    OpSbufAlloc 2%nat  gemm8b_b_k0_2 true;
    OpSbufAlloc 3%nat  gemm8b_b_k0_3 true;
    OpSbufAlloc 4%nat  gemm8b_b_k1_0 true;
    OpSbufAlloc 5%nat  gemm8b_b_k1_1 true;
    OpSbufAlloc 6%nat  gemm8b_b_k1_2 true;
    OpSbufAlloc 7%nat  gemm8b_b_k1_3 true;
    OpSbufAlloc 8%nat  gemm8b_a_s0_0 true;
    OpSbufAlloc 9%nat  gemm8b_a_s0_1 true;
    OpSbufAlloc 10%nat gemm8b_a_s1_0 true;
    OpSbufAlloc 11%nat gemm8b_a_s1_1 true;
    OpSbufAlloc 12%nat gemm8b_c_sbuf false ] ++
  (* 4 K-loop steps reusing resident B-strip and alternating A stages, 0 transpose banks *)
  trn_gemm_8bank_k0_ops ++
  trn_gemm_8bank_kstep_ops ++
  trn_gemm_8bank_kstep_ops ++
  trn_gemm_8bank_kstep_ops ++
  (* Drain all 8 PSUM accumulation banks 0..7 to c_sbuf *)
  [ OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy;
    OpPsumDrain 5 TrnVector TrnOpTensorCopy;
    OpPsumDrain 6 TrnVector TrnOpTensorCopy;
    OpPsumDrain 7 TrnVector TrnOpTensorCopy;
    OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat;
    OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;  OpSbufFree 5%nat;
    OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;  OpSbufFree 1%nat;
    OpSbufFree 0%nat ].

Theorem trn_gemm_8bank_pretransposed_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_gemm_8bank_pretransposed_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_gemm_8bank_pretransposed_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_gemm_8bank_pretransposed_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_gemm_8bank_pretransposed_ok.
Qed.

(** *** 1b. Pre-transposed systolic dot equivalence without [nc_transpose] *)

Theorem trn_pretransposed_dot_eq : forall kp A_pre A B m n,
  (forall k, (k < kp)%nat -> A_pre k m = A m k) ->
  trn_systolic_dot kp A_pre B m n = trn_logical_dot kp A B m n.
Proof.
  intros kp A_pre A B m n Hpre.
  unfold trn_systolic_dot, trn_logical_dot.
  f_equal. apply map_ext_in. intros k Hk.
  apply in_seq in Hk. rewrite Hpre by lia. reflexivity.
Qed.

(** *** 1c. Static N-tail peeling for [transpose_matmul] ([N = 10944 = 10*1024 + 512 + 192]) *)

Definition trn_transpose_matmul_N : nat := Z.to_nat 10944.

Theorem trn_transpose_matmul_10944_peel_decomp :
  trn_transpose_matmul_N = (10 * 1024 + 512 + 192)%nat /\
  length (trn_peel_tiles trn_transpose_matmul_N 512%nat) = 22%nat /\
  nth 20%nat (trn_peel_tiles trn_transpose_matmul_N 512%nat) (0%nat, 0%nat) =
    (Z.to_nat 10240, 512%nat) /\
  nth 21%nat (trn_peel_tiles trn_transpose_matmul_N 512%nat) (0%nat, 0%nat) =
    (Z.to_nat 10752, 192%nat).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem trn_transpose_matmul_10944_peel_valid_complete_disjoint :
  (forall s l, In (s, l) (trn_peel_tiles trn_transpose_matmul_N 512%nat) ->
     (1 <= l <= 512 /\ s + l <= trn_transpose_matmul_N)%nat) /\
  (forall x, (x < trn_transpose_matmul_N)%nat ->
     exists s l, In (s, l) (trn_peel_tiles trn_transpose_matmul_N 512%nat) /\ (s <= x < s + l)%nat) /\
  (forall i1 i2 x,
     i1 <> i2 ->
     (i1 < length (trn_peel_tiles trn_transpose_matmul_N 512%nat))%nat ->
     (i2 < length (trn_peel_tiles trn_transpose_matmul_N 512%nat))%nat ->
     let '(s1, l1) := nth i1 (trn_peel_tiles trn_transpose_matmul_N 512%nat) (0%nat, 0%nat) in
     let '(s2, l2) := nth i2 (trn_peel_tiles trn_transpose_matmul_N 512%nat) (0%nat, 0%nat) in
     ~ ((s1 <= x < s1 + l1)%nat /\ (s2 <= x < s2 + l2)%nat)).
Proof.
  apply (trn_peel_512_tiles_complete_and_disjoint trn_transpose_matmul_N).
Qed.

(** *** 1d. Batch-slice HBM disjointness for [bmm] *)

Definition trn_bmm_in_batch_slice (b stride addr : Z) : Prop :=
  b * stride <= addr < (b + 1) * stride.

Theorem trn_bmm_batch_slice_disjoint : forall b1 b2 stride addr,
  0 < stride ->
  b1 <> b2 ->
  ~ (trn_bmm_in_batch_slice b1 stride addr /\ trn_bmm_in_batch_slice b2 stride addr).
Proof.
  intros b1 b2 stride addr Hstride Hneq [H1 H2].
  unfold trn_bmm_in_batch_slice in *.
  destruct (proj1 (Z.lt_gt_cases b1 b2) Hneq) as [Hlt | Hgt]; nia.
Qed.

Theorem trn_bmm_3d_index_disjoint : forall b1 b2 M N m1 n1 m2 n2,
  0 < M ->
  0 < N ->
  0 <= m1 < M ->
  0 <= n1 < N ->
  0 <= m2 < M ->
  0 <= n2 < N ->
  b1 <> b2 ->
  b1 * (M * N) + m1 * N + n1 <> b2 * (M * N) + m2 * N + n2.
Proof.
  intros b1 b2 M N m1 n1 m2 n2 HM HN Hm1 Hn1 Hm2 Hn2 Hneq Heq.
  eapply (trn_bmm_batch_slice_disjoint b1 b2 (M * N) (b1 * (M * N) + m1 * N + n1));
    [nia | exact Hneq | split; unfold trn_bmm_in_batch_slice].
  - nia.
  - rewrite Heq. nia.
Qed.

(** *** 1e. [rmsnorm_matmul] ([b = 0]) specialization *)

Local Lemma trn_vec_add_zeros_r : forall a,
  trn_vec_add a (repeat 0 (length a)) = a.
Proof.
  induction a as [|x a' IH]; cbn; [reflexivity|].
  unfold trn_vec_add in *. cbn. rewrite Z.add_0_r, IH. reflexivity.
Qed.

Local Lemma trn_repeat_zero_abs_bound : forall n,
  Forall (fun y => Z.abs y <= 0) (repeat 0 n).
Proof.
  induction n as [|n IH]; cbn; constructor; [lia | exact IH].
Qed.

Theorem trn_rmsnorm_matmul_denom_in_trn1_rsqrt_domain : forall scale Ba eps_scaled a,
  0 < scale ->
  0 <= Ba ->
  0 < eps_scaled ->
  a <> [] ->
  scale * scale <= eps_scaled * 1000000 ->
  Ba * Ba + eps_scaled <= 1000000 * (scale * scale) ->
  Forall (fun x => Z.abs x <= Ba) a ->
  let n := Z.of_nat (length a) in
  trn_in_domain_q (trn1_lut_params TrnActRsqrt)
    (trn_sum_squares a + n * eps_scaled)
    (n * (scale * scale)).
Proof.
  intros scale Ba eps_scaled a Hscale HBa Heps Hne Hlo Hhi Ha n.
  pose proof (trn_add_rmsnorm_denom_in_trn1_rsqrt_domain scale Ba 0 eps_scaled a (repeat 0 (length a))
                Hscale HBa ltac:(lia) Heps ltac:(rewrite repeat_length; reflexivity) Hne Hlo
                ltac:(nia) Ha (trn_repeat_zero_abs_bound (length a))) as Hdom.
  rewrite trn_vec_add_zeros_r in Hdom.
  exact Hdom.
Qed.

Theorem trn_rmsnorm_matmul_error_envelope :
  forall params native_overwrite native_accum steps final products
         (unit_scale eps_rms eta_bf16 : Q)
         (x_hw x_ref x_bf16 ws : list Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    (0 < unit_scale)%Q ->
    (0 <= eps_rms)%Q ->
    length x_hw = length x_ref ->
    length x_bf16 = length x_ref ->
    length ws = length x_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_rms)%Q) (combine x_hw x_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= trn_u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine x_bf16 x_hw) ->
    (inject_Z (mma_sum products) / unit_scale == q_dot x_bf16 ws)%Q ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      let y_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
      let y_ref := q_dot x_ref ws in
      let mma_budget :=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products) in
      (Qabs (y_hw - y_ref) <=
        inject_Z mma_budget / unit_scale +
        q_abs_weighted_sum ws (q_fused_input_err_terms eps_rms trn_u_bf16 eta_bf16 x_ref))%Q.
Proof.
  intros params native_overwrite native_accum steps final products
         unit_scale eps_rms eta_bf16 x_hw x_ref x_bf16 ws
         Hconf Hchain Hprod Hunit Heps Hlh Hlb Hlw Hrms Hbf Halign.
  apply (trn_add_rmsnorm_gemm_error_envelope
           params native_overwrite native_accum steps final products
           unit_scale eps_rms trn_u_bf16 eta_bf16 x_hw x_ref x_bf16 ws);
    try assumption; unfold trn_u_bf16; lra.
Qed.

End Pass1GemmScheduleGeneralization.

(** ** Pass 2: [TrnGemmEpilogueNormFusion] ([matmul_add_rmsnorm]) *)

Section Pass2GemmEpilogueNormFusion.
Open Scope Z_scope.

(** SBUF layout for fused [Matmul(A, B) + C -> RMSNorm] (2x2 GEMM, zero HBM spill):
    - [a_raw_0..1], [a_t_0..1]: 4x 128x128 BF16 (256B/part each), [0, 1024)
    - [b_0..1]: 2x 128x512 BF16 (1024B/part each), [1024, 3072)
    - [ab_sbuf]: 4x 128x512 FP32 GEMM drain (8192B/part), [3072, 11264)
    - [c_sbuf]:  4x 128x512 BF16 residual input (4096B/part), [11264, 15360)
    - [h_sbuf]:  4x 128x512 FP32 [H = AB + C] (8192B/part), [15360, 23552)
    - [sq_sum]:  128x1 FP32 [activation_reduce(square)] (4B/part), [23552, 23556)
    - [rms_inv]: 128x1 FP32 [rsqrt(mean + eps)] (4B/part), [23556, 23560)
    - [gamma]:   128x1024 BF16 broadcast scale (2048B/part), [23560, 25608)
    - [out_sbuf]: 4x 128x512 BF16 final output (4096B/part), [25608, 29704) *)
Definition mar_a_raw_0  : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition mar_a_raw_1  : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition mar_a_t_0    : trn_sbuf_rect := trn_full_part_rect 512 256.
Definition mar_a_t_1    : trn_sbuf_rect := trn_full_part_rect 768 256.
Definition mar_b_0      : trn_sbuf_rect := trn_full_part_rect 1024 1024.
Definition mar_b_1      : trn_sbuf_rect := trn_full_part_rect 2048 1024.
Definition mar_ab_sbuf  : trn_sbuf_rect := trn_full_part_rect 3072 8192.
Definition mar_c_sbuf   : trn_sbuf_rect := trn_full_part_rect 11264 4096.
Definition mar_h_sbuf   : trn_sbuf_rect := trn_full_part_rect 15360 8192.
Definition mar_sq_sum   : trn_sbuf_rect := trn_full_part_rect 23552 4.
Definition mar_rms_inv  : trn_sbuf_rect := trn_full_part_rect 23556 4.
Definition mar_gamma    : trn_sbuf_rect := trn_full_part_rect 23560 2048.
Definition mar_out_sbuf : trn_sbuf_rect := trn_full_part_rect 25608 4096.

Definition trn_matmul_add_rmsnorm_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  mar_a_raw_0  true;
    OpSbufAlloc 1%nat  mar_a_raw_1  true;
    OpSbufAlloc 2%nat  mar_a_t_0    true;
    OpSbufAlloc 3%nat  mar_a_t_1    true;
    OpSbufAlloc 4%nat  mar_b_0      true;
    OpSbufAlloc 5%nat  mar_b_1      true;
    OpSbufAlloc 6%nat  mar_ab_sbuf  false;
    OpSbufAlloc 7%nat  mar_c_sbuf   true;
    OpSbufAlloc 8%nat  mar_h_sbuf   false;
    OpSbufAlloc 9%nat  mar_sq_sum   false;
    OpSbufAlloc 10%nat mar_rms_inv  false;
    OpSbufAlloc 11%nat mar_gamma    true;
    OpSbufAlloc 12%nat mar_out_sbuf false ] ++
  (* K0: transpose A tiles via PSUM bank 4, seed 2x2 GEMM in PSUM banks 0..3 *)
  trn_psum_transpose_ops 4 ++
  trn_psum_transpose_ops 4 ++
  [ OpPsumOverwrite 0; OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3 ] ++
  (* K1: transpose next A tiles via PSUM bank 4, accumulate into PSUM banks 0..3 *)
  trn_psum_transpose_ops 4 ++
  trn_psum_transpose_ops 4 ++
  [ OpPsumAccum 0; OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3;
    (* Drain AB from PSUM banks 0..3 into SBUF ab_sbuf; epilogue H = AB + C,
       activation_reduce(square), rsqrt, and scale stay strictly in SBUF *)
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat;
    OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;  OpSbufFree 5%nat;
    OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;  OpSbufFree 1%nat;
    OpSbufFree 0%nat ].

Theorem trn_matmul_add_rmsnorm_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_matmul_add_rmsnorm_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_matmul_add_rmsnorm_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_matmul_add_rmsnorm_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_matmul_add_rmsnorm_lifecycle_ok.
Qed.

(** Zero-premise [TrnActRsqrt] domain discharge for the epilogue [H = AB + C] row. *)
Theorem trn_matmul_add_rmsnorm_denom_in_trn1_rsqrt_domain :
  forall scale Bab Bc eps_scaled ab_row c_row,
    0 < scale ->
    0 <= Bab ->
    0 <= Bc ->
    0 < eps_scaled ->
    length ab_row = length c_row ->
    ab_row <> [] ->
    scale * scale <= eps_scaled * 1000000 ->
    (Bab + Bc) * (Bab + Bc) + eps_scaled <= 1000000 * (scale * scale) ->
    Forall (fun x => Z.abs x <= Bab) ab_row ->
    Forall (fun y => Z.abs y <= Bc) c_row ->
    let n := Z.of_nat (length ab_row) in
    trn_in_domain_q (trn1_lut_params TrnActRsqrt)
      (trn_sum_squares (trn_vec_add ab_row c_row) + n * eps_scaled)
      (n * (scale * scale)).
Proof.
  intros scale Bab Bc eps_scaled ab_row c_row.
  apply trn_add_rmsnorm_denom_in_trn1_rsqrt_domain.
Qed.

(** End-to-end [matmul_add_rmsnorm] error envelope composing:
    1. BF16->FP32 [nc_matmul] contraction error ([trn_bf16_matmul_chain_error]),
    2. Residual add [H = AB + C] perturbation,
    3. Zero-premise [TrnActRsqrt] domain discharge for [H],
    4. Epilogue RMSNorm scaling perturbation [y = H * r_inv * gamma],
    5. BF16 output rounding ([trn_bf16_output_round_error]). *)
Theorem trn_matmul_add_rmsnorm_error_envelope :
  forall params native_overwrite native_accum steps final products
         (scale Bab Bc eps_scaled : Z) (ab_row c_row : list Z)
         (unit_scale c_val r_hw r_ref gamma y_bf16 eps_r u_bf16 eta_bf16 : Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    0 < scale ->
    0 <= Bab ->
    0 <= Bc ->
    0 < eps_scaled ->
    length ab_row = length c_row ->
    ab_row <> [] ->
    scale * scale <= eps_scaled * 1000000 ->
    (Bab + Bc) * (Bab + Bc) + eps_scaled <= 1000000 * (scale * scale) ->
    Forall (fun x => Z.abs x <= Bab) ab_row ->
    Forall (fun y => Z.abs y <= Bc) c_row ->
    (0 < unit_scale)%Q ->
    (0 <= eps_r)%Q ->
    (0 <= u_bf16)%Q ->
    (Qabs (r_hw - r_ref) <= eps_r)%Q ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      let n := Z.of_nat (length ab_row) in
      trn_in_domain_q (trn1_lut_params TrnActRsqrt)
        (trn_sum_squares (trn_vec_add ab_row c_row) + n * eps_scaled)
        (n * (scale * scale)) /\
      let ab_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
      let ab_ref := (inject_Z (mma_sum products) / unit_scale)%Q in
      let h_hw := (ab_hw + c_val)%Q in
      let h_ref := (ab_ref + c_val)%Q in
      let y_hw := (h_hw * r_hw * gamma)%Q in
      let y_ref := (h_ref * r_ref * gamma)%Q in
      let mma_budget :=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products) in
      let eps_mma := (inject_Z mma_budget / unit_scale)%Q in
      let eps_norm := ((eps_mma * Qabs r_hw + Qabs h_ref * eps_r) * Qabs gamma)%Q in
      (Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
      (Qabs (y_bf16 - y_ref) <=
        (1 + u_bf16) * eps_norm + u_bf16 * Qabs y_ref + eta_bf16)%Q.
Proof.
  intros params native_overwrite native_accum steps final products
         scale Bab Bc eps_scaled ab_row c_row
         unit_scale c_val r_hw r_ref gamma y_bf16 eps_r u_bf16 eta_bf16
         Hconf Hchain Hprod Hscale HBab HBc Heps Hlen Hne Hlo Hhi Hab Hc
         Hunit Hepsr Hu Hr_err.
  destruct (trn_bf16_matmul_chain_error params native_overwrite native_accum steps final products
              Hconf Hchain Hprod) as [final_units [Hfin Hmma_z]].
  exists final_units. split; [exact Hfin|].
  split.
  - apply (trn_matmul_add_rmsnorm_denom_in_trn1_rsqrt_domain
             scale Bab Bc eps_scaled ab_row c_row); assumption.
  - cbn zeta. intros Hround.
    set (hw_z := mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units).
    set (mma_budget :=
      accumulation_error_budget (length steps * mma_rounding_allowances params)
        (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) in *.
    set (ab_hw := (inject_Z hw_z / unit_scale)%Q).
    set (ab_ref := (inject_Z (mma_sum products) / unit_scale)%Q).
    set (h_hw := (ab_hw + c_val)%Q).
    set (h_ref := (ab_ref + c_val)%Q).
    set (y_hw := (h_hw * r_hw * gamma)%Q).
    set (y_ref := (h_ref * r_ref * gamma)%Q).
    set (eps_mma := (inject_Z mma_budget / unit_scale)%Q).
    set (eps_norm := ((eps_mma * Qabs r_hw + Qabs h_ref * eps_r) * Qabs gamma)%Q).
    assert (Hmma_q : (Qabs (ab_hw - ab_ref) <= eps_mma)%Q).
    { subst ab_hw ab_ref eps_mma.
      assert (Hsub :
        (inject_Z hw_z / unit_scale - inject_Z (mma_sum products) / unit_scale ==
         inject_Z (hw_z - mma_sum products) * / unit_scale)%Q).
      { unfold Qdiv, Z.sub. rewrite inject_Z_plus, inject_Z_opp. ring. }
      rewrite Hsub, Qabs_Qmult, Qabs_inject_Z.
      assert (Hinv_pos : (0 < / unit_scale)%Q) by (apply Qinv_lt_0_compat; exact Hunit).
      rewrite (Qabs_pos (/ unit_scale)) by lra.
      unfold Qdiv. apply Qmult_le_compat_r; [|lra].
      rewrite <- Zle_Qle. exact Hmma_z. }
    assert (Hh_err : (Qabs (h_hw - h_ref) <= eps_mma)%Q).
    { subst h_hw h_ref.
      setoid_replace ((ab_hw + c_val) - (ab_ref + c_val))%Q with (ab_hw - ab_ref)%Q by ring.
      exact Hmma_q. }
    assert (Heps_mma_nonneg : (0 <= eps_mma)%Q).
    { pose proof (Qabs_nonneg (ab_hw - ab_ref)). lra. }
    assert (Hnorm_err : (Qabs (y_hw - y_ref) <= eps_norm)%Q).
    { subst y_hw y_ref eps_norm.
      assert (Hfac : (h_hw * r_hw * gamma - h_ref * r_ref * gamma ==
                      ((h_hw - h_ref) * r_hw + h_ref * (r_hw - r_ref)) * gamma)%Q) by ring.
      rewrite Hfac, Qabs_Qmult.
      assert (Hinner : (Qabs ((h_hw - h_ref) * r_hw + h_ref * (r_hw - r_ref)) <=
                        eps_mma * Qabs r_hw + Qabs h_ref * eps_r)%Q).
      { pose proof (Qabs_triangle ((h_hw - h_ref) * r_hw) (h_ref * (r_hw - r_ref))) as Htri.
        rewrite !Qabs_Qmult in Htri.
        assert (Ht1 : (Qabs (h_hw - h_ref) * Qabs r_hw <= eps_mma * Qabs r_hw)%Q).
        { apply Qmult_le_compat_r; [exact Hh_err | apply Qabs_nonneg]. }
        assert (Ht2 : (Qabs h_ref * Qabs (r_hw - r_ref) <= Qabs h_ref * eps_r)%Q).
        { apply Qmult_le_compat_l; [exact Hr_err | apply Qabs_nonneg]. }
        lra. }
      apply Qmult_le_compat_r; [exact Hinner | apply Qabs_nonneg]. }
    assert (Heps_norm_nonneg : (0 <= eps_norm)%Q).
    { pose proof (Qabs_nonneg (y_hw - y_ref)). lra. }
    apply (trn_bf16_output_round_error y_hw y_ref y_bf16 eps_norm u_bf16 eta_bf16);
      assumption.
Qed.

End Pass2GemmEpilogueNormFusion.

(** ** Pass 3: [TrnDualProjSwiGluFusion] ([swiglu]) *)

Section Pass3DualProjSwiGluFusion.
Open Scope Z_scope.

(** *** 3a. Dual-projection SwiGLU 7-bank PSUM lifecycle (zero intermediate HBM spill) *)

(** SBUF layout for fused SwiGLU ([down(silu(X W_gate) * (X W_up))]):
    - [x_raw], [x_t]: shared stationary input [X] (256B/part each), [0, 512)
    - [w_gate_0..1]: dual moving [W_gate] tiles (1024B/part each), [512, 2560)
    - [w_up_0..1]:   dual moving [W_up] tiles   (1024B/part each), [2560, 4608)
    - [gate_sbuf]:   2x 128x512 FP32 gate proj  (4096B/part), [4608, 8704)
    - [up_sbuf]:     2x 128x512 FP32 up proj    (4096B/part), [8704, 12800)
    - [silu_sbuf]:   2x 128x512 FP32 [nl.silu]  (4096B/part), [12800, 16896)
    - [hid_sbuf]:    2x 128x512 BF16 [silu*up]  (2048B/part), [16896, 18944)
    - [hid_t_sbuf]:  128x128 BF16 PE transpose  (256B/part),  [18944, 19200)
    - [w_down_0..1]: 2x 128x512 BF16 [W_down]   (1024B/part each), [19200, 21248)
    - [out_sbuf]:    2x 128x512 BF16 output     (2048B/part), [21248, 23296) *)
Definition swiglu_x_raw    : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition swiglu_x_t      : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition swiglu_w_gate_0 : trn_sbuf_rect := trn_full_part_rect 512 1024.
Definition swiglu_w_gate_1 : trn_sbuf_rect := trn_full_part_rect 1536 1024.
Definition swiglu_w_up_0   : trn_sbuf_rect := trn_full_part_rect 2560 1024.
Definition swiglu_w_up_1   : trn_sbuf_rect := trn_full_part_rect 3584 1024.
Definition swiglu_gate     : trn_sbuf_rect := trn_full_part_rect 4608 4096.
Definition swiglu_up       : trn_sbuf_rect := trn_full_part_rect 8704 4096.
Definition swiglu_silu     : trn_sbuf_rect := trn_full_part_rect 12800 4096.
Definition swiglu_hid      : trn_sbuf_rect := trn_full_part_rect 16896 2048.
Definition swiglu_hid_t    : trn_sbuf_rect := trn_full_part_rect 18944 256.
Definition swiglu_w_down_0 : trn_sbuf_rect := trn_full_part_rect 19200 1024.
Definition swiglu_w_down_1 : trn_sbuf_rect := trn_full_part_rect 20224 1024.
Definition swiglu_out      : trn_sbuf_rect := trn_full_part_rect 21248 2048.

(** 7-bank PSUM partition:
    - Bank 0: PE transpose bank for [X -> X_T] and [hidden -> hidden_T]
    - Banks 1, 2: [X_T @ W_gate] (2 N-tiles)
    - Banks 3, 4: [X_T @ W_up]   (2 N-tiles, sharing stationary [X_T])
    - Banks 5, 6: [hidden_T @ W_down] down-projection accumulation *)
Definition trn_swiglu_dual_proj_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  swiglu_x_raw    true;
    OpSbufAlloc 1%nat  swiglu_x_t      true;
    OpSbufAlloc 2%nat  swiglu_w_gate_0 true;
    OpSbufAlloc 3%nat  swiglu_w_gate_1 true;
    OpSbufAlloc 4%nat  swiglu_w_up_0   true;
    OpSbufAlloc 5%nat  swiglu_w_up_1   true;
    OpSbufAlloc 6%nat  swiglu_gate     false;
    OpSbufAlloc 7%nat  swiglu_up       false;
    OpSbufAlloc 8%nat  swiglu_silu     false;
    OpSbufAlloc 9%nat  swiglu_hid      false;
    OpSbufAlloc 10%nat swiglu_hid_t    false;
    OpSbufAlloc 11%nat swiglu_w_down_0 true;
    OpSbufAlloc 12%nat swiglu_w_down_1 true;
    OpSbufAlloc 13%nat swiglu_out      false ] ++
  (* K0: transpose shared X via bank 0, seed gate (banks 1..2) and up (banks 3..4) *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3; OpPsumOverwrite 4 ] ++
  (* K1: transpose next X slice via bank 0, accumulate gate & up *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3; OpPsumAccum 4;
    (* Drain gate & up to SBUF; Scalar nl.silu and Vector mul stay in SBUF *)
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy ] ++
  (* Down-projection: transpose hidden slices via bank 0, accumulate into PSUM banks 5..6 *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumOverwrite 5; OpPsumOverwrite 6 ] ++
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 5; OpPsumAccum 6;
    OpPsumDrain 5 TrnVector TrnOpTensorCopy;
    OpPsumDrain 6 TrnVector TrnOpTensorCopy;
    OpSbufFree 13%nat; OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat;
    OpSbufFree 9%nat;  OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;
    OpSbufFree 5%nat;  OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;
    OpSbufFree 1%nat;  OpSbufFree 0%nat ].

Theorem trn_swiglu_dual_proj_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_swiglu_dual_proj_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_swiglu_dual_proj_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_swiglu_dual_proj_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_swiglu_dual_proj_lifecycle_ok.
Qed.

(** *** 3b. [TrnActSilu] domain discharge ([|g| <= 16]) *)

Theorem trn_silu_in_trn1_domain : forall g_num scale,
  0 < scale ->
  Z.abs g_num <= 16 * scale ->
  trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale.
Proof.
  intros g_num scale Hscale Hbound.
  unfold trn_in_domain_q.
  cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den].
  repeat split; lia.
Qed.

Theorem trn_silu_vec_in_trn1_domain : forall scale gs,
  0 < scale ->
  Forall (fun g => Z.abs g <= 16 * scale) gs ->
  Forall (fun g => trn_in_domain_q (trn1_lut_params TrnActSilu) g scale) gs.
Proof.
  intros scale gs Hscale Hall.
  eapply Forall_impl; [|exact Hall].
  intros g Hg. apply trn_silu_in_trn1_domain; assumption.
Qed.

(** *** 3c. Bilinear product [QArith] error bound & composed SwiGLU error envelope *)

Theorem trn_bilinear_mul_error_bound : forall s s' u u' : Q,
  (Qabs (s' * u' - s * u) <= Qabs (s' - s) * Qabs u' + Qabs s * Qabs (u' - u))%Q.
Proof.
  intros s s' u u'.
  assert (Hsplit : (s' * u' - s * u == (s' - s) * u' + s * (u' - u))%Q) by ring.
  rewrite Hsplit.
  pose proof (Qabs_triangle ((s' - s) * u') (s * (u' - u))) as Htri.
  rewrite !Qabs_Qmult in Htri.
  exact Htri.
Qed.

Theorem trn_swiglu_error_envelope :
  forall params native_overwrite native_accum
         gate_steps gate_final gate_products
         up_steps up_final up_products
         (g_num scale : Z)
         (unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16 : Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum gate_steps gate_final ->
    mma_chain_products bf16_mma_normal_spec gate_steps = Some gate_products ->
    trn_bf16_matmul_chain params native_overwrite native_accum up_steps up_final ->
    mma_chain_products bf16_mma_normal_spec up_steps = Some up_products ->
    0 < scale ->
    Z.abs g_num <= 16 * scale ->
    (0 < unit_scale)%Q ->
    (0 <= eps_silu)%Q ->
    (0 <= u_bf16)%Q ->
    (Qabs (s_hw - s_ref) <= eps_silu)%Q ->
    exists gate_units up_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) gate_final = Some gate_units /\
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) up_final = Some up_units /\
      trn_in_domain_q (trn1_lut_params TrnActSilu) g_num scale /\
      let u_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) up_units) / unit_scale)%Q in
      let u_ref := (inject_Z (mma_sum up_products) / unit_scale)%Q in
      let up_budget :=
        accumulation_error_budget (length up_steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum up_products) in
      let eps_up := (inject_Z up_budget / unit_scale)%Q in
      let y_hw := (s_hw * u_hw)%Q in
      let y_ref := (s_ref * u_ref)%Q in
      let eps_swiglu := (eps_silu * Qabs u_hw + Qabs s_ref * eps_up)%Q in
      (Qabs (y_hw - y_ref) <= eps_swiglu)%Q /\
      ((Qabs (y_bf16 - y_hw) <= u_bf16 * Qabs y_hw + eta_bf16)%Q ->
       (Qabs (y_bf16 - y_ref) <=
         (1 + u_bf16) * eps_swiglu + u_bf16 * Qabs y_ref + eta_bf16)%Q).
Proof.
  intros params native_overwrite native_accum
         gate_steps gate_final gate_products
         up_steps up_final up_products
         g_num scale unit_scale s_ref s_hw eps_silu y_bf16 u_bf16 eta_bf16
         Hconf Hgate_ch Hgate_pr Hup_ch Hup_pr Hscale Hg_bnd Hunit Hsilu Hu Hs_err.
  destruct (trn_bf16_matmul_chain_error params native_overwrite native_accum
              gate_steps gate_final gate_products Hconf Hgate_ch Hgate_pr)
    as [gate_units [Hgate_fin _]].
  destruct (trn_bf16_matmul_chain_error params native_overwrite native_accum
              up_steps up_final up_products Hconf Hup_ch Hup_pr)
    as [up_units [Hup_fin Hup_z]].
  exists gate_units, up_units.
  split; [exact Hgate_fin|].
  split; [exact Hup_fin|].
  split; [apply trn_silu_in_trn1_domain; assumption|].
  cbn zeta.
  set (up_hw_z := mma_scale (mma_seed_scale bf16_mma_normal_spec) up_units).
  set (up_budget :=
    accumulation_error_budget (length up_steps * mma_rounding_allowances params)
      (mma_denominator params) (mma_flush_noise params) (mma_abs_sum up_products)) in *.
  set (u_hw := (inject_Z up_hw_z / unit_scale)%Q).
  set (u_ref := (inject_Z (mma_sum up_products) / unit_scale)%Q).
  set (eps_up := (inject_Z up_budget / unit_scale)%Q).
  set (y_hw := (s_hw * u_hw)%Q).
  set (y_ref := (s_ref * u_ref)%Q).
  set (eps_swiglu := (eps_silu * Qabs u_hw + Qabs s_ref * eps_up)%Q).
  assert (Hup_q : (Qabs (u_hw - u_ref) <= eps_up)%Q).
  { subst u_hw u_ref eps_up.
    assert (Hsub :
      (inject_Z up_hw_z / unit_scale - inject_Z (mma_sum up_products) / unit_scale ==
       inject_Z (up_hw_z - mma_sum up_products) * / unit_scale)%Q).
    { unfold Qdiv, Z.sub. rewrite inject_Z_plus, inject_Z_opp. ring. }
    rewrite Hsub, Qabs_Qmult, Qabs_inject_Z.
    assert (Hinv_pos : (0 < / unit_scale)%Q) by (apply Qinv_lt_0_compat; exact Hunit).
    rewrite (Qabs_pos (/ unit_scale)) by lra.
    unfold Qdiv. apply Qmult_le_compat_r; [|lra].
    rewrite <- Zle_Qle. exact Hup_z. }
  assert (Hbilin : (Qabs (y_hw - y_ref) <= eps_swiglu)%Q).
  { subst y_hw y_ref eps_swiglu.
    pose proof (trn_bilinear_mul_error_bound s_ref s_hw u_ref u_hw) as Hb.
    assert (Ht1 : (Qabs (s_hw - s_ref) * Qabs u_hw <= eps_silu * Qabs u_hw)%Q).
    { apply Qmult_le_compat_r; [exact Hs_err | apply Qabs_nonneg]. }
    assert (Ht2 : (Qabs s_ref * Qabs (u_hw - u_ref) <= Qabs s_ref * eps_up)%Q).
    { apply Qmult_le_compat_l; [exact Hup_q | apply Qabs_nonneg]. }
    lra. }
  split; [exact Hbilin|].
  intro Hround.
  assert (Heps_nonneg : (0 <= eps_swiglu)%Q).
  { pose proof (Qabs_nonneg (y_hw - y_ref)). lra. }
  apply (trn_bf16_output_round_error y_hw y_ref y_bf16 eps_swiglu u_bf16 eta_bf16);
    assumption.
Qed.

End Pass3DualProjSwiGluFusion.

(** ** Pass 4: [TrnLowRankLoraFusion] ([lora]) *)

Section Pass4LowRankLoraFusion.
Open Scope Z_scope.

(** *** 4a. Fused LoRA PSUM lifecycle (zero intermediate HBM spill) *)

(** SBUF layout for fused LoRA ([Y = X W + (X A) B]):
    - [x_raw], [x_t]: 128x128 BF16 input slices (256B/part each), [0, 512)
    - [a_tile]:   128x128 BF16 low-rank adapter A (256B/part), [512, 768)
    - [h_sbuf]:   128x128 BF16 intermediate [H = XA] (256B/part), [768, 1024)
    - [h_t_sbuf]: 128x128 BF16 transposed [H^T] (256B/part), [1024, 1280)
    - [b_0..3]:   4x 128x512 BF16 low-rank adapter B (1024B/part each), [1280, 5376)
    - [w_0..3]:   4x 128x512 BF16 base weight W (1024B/part each), [5376, 9472)
    - [out_sbuf]: 4x 128x512 BF16 output (4096B/part), [9472, 13568) *)
Definition lora_x_raw    : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition lora_x_t      : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition lora_a_tile   : trn_sbuf_rect := trn_full_part_rect 512 256.
Definition lora_h_sbuf   : trn_sbuf_rect := trn_full_part_rect 768 256.
Definition lora_h_t_sbuf : trn_sbuf_rect := trn_full_part_rect 1024 256.
Definition lora_b_0      : trn_sbuf_rect := trn_full_part_rect 1280 1024.
Definition lora_b_1      : trn_sbuf_rect := trn_full_part_rect 2304 1024.
Definition lora_b_2      : trn_sbuf_rect := trn_full_part_rect 3328 1024.
Definition lora_b_3      : trn_sbuf_rect := trn_full_part_rect 4352 1024.
Definition lora_w_0      : trn_sbuf_rect := trn_full_part_rect 5376 1024.
Definition lora_w_1      : trn_sbuf_rect := trn_full_part_rect 6400 1024.
Definition lora_w_2      : trn_sbuf_rect := trn_full_part_rect 7424 1024.
Definition lora_w_3      : trn_sbuf_rect := trn_full_part_rect 8448 1024.
Definition lora_out_sbuf : trn_sbuf_rect := trn_full_part_rect 9472 4096.

(** 5-bank PSUM partition:
    - Bank 0: [H = X A] accumulation, drained to SBUF [h_sbuf], then reused to
      transpose [H -> H^T] and [X -> X^T]
    - Banks 1..4: seeded with [H^T @ B] ([accumulate=False]), then accumulated
      in-place with [X^T @ W] ([accumulate=True]) across K-tiles, drained to [out_sbuf] *)
Definition trn_lora_fused_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  lora_x_raw    true;
    OpSbufAlloc 1%nat  lora_x_t      true;
    OpSbufAlloc 2%nat  lora_a_tile   true;
    OpSbufAlloc 3%nat  lora_h_sbuf   false;
    OpSbufAlloc 4%nat  lora_h_t_sbuf false;
    OpSbufAlloc 5%nat  lora_b_0      true;
    OpSbufAlloc 6%nat  lora_b_1      true;
    OpSbufAlloc 7%nat  lora_b_2      true;
    OpSbufAlloc 8%nat  lora_b_3      true;
    OpSbufAlloc 9%nat  lora_w_0      true;
    OpSbufAlloc 10%nat lora_w_1      true;
    OpSbufAlloc 11%nat lora_w_2      true;
    OpSbufAlloc 12%nat lora_w_3      true;
    OpSbufAlloc 13%nat lora_out_sbuf false;
    (* Phase 1: low-rank H = X A in PSUM bank 0 (2 K-tiles), drain to SBUF h_sbuf *)
    OpPsumOverwrite 0;
    OpPsumAccum 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy ] ++
  (* Transpose H -> H^T via PSUM bank 0 into SBUF h_t_sbuf *)
  trn_psum_transpose_ops 0 ++
  (* Phase 2: seed PSUM banks 1..4 with H^T @ B (accumulate=False) *)
  [ OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3; OpPsumOverwrite 4 ] ++
  (* Phase 3: accumulate X^T @ W (accumulate=True) across 2 K-tiles into PSUM banks 1..4 *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3; OpPsumAccum 4 ] ++
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3; OpPsumAccum 4;
    (* Drain fused output Y = H^T @ B + X^T @ W from PSUM banks 1..4 *)
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy;
    OpSbufFree 13%nat; OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat;
    OpSbufFree 9%nat;  OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;
    OpSbufFree 5%nat;  OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;
    OpSbufFree 1%nat;  OpSbufFree 0%nat ].

Theorem trn_lora_fused_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_lora_fused_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_lora_fused_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_lora_fused_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_lora_fused_lifecycle_ok.
Qed.

(** *** 4b. Exact algebraic linearity [(X W) + (X A) B = X (W + A B)] *)

Local Lemma fold_right_Zadd_map_add : forall {T : Type} (f g : T -> Z) (l : list T),
  fold_right Z.add 0 (map (fun x => f x + g x) l) =
  fold_right Z.add 0 (map f l) + fold_right Z.add 0 (map g l).
Proof.
  intros T f g l. induction l as [|a l' IH]; cbn; lia.
Qed.

Local Lemma fold_right_Zadd_map_mul_r : forall {T : Type} (f : T -> Z) (c : Z) (l : list T),
  fold_right Z.add 0 (map (fun x => f x * c) l) =
  fold_right Z.add 0 (map f l) * c.
Proof.
  intros T f c l. induction l as [|a l' IH]; cbn; [lia | rewrite IH; ring].
Qed.

Local Lemma fold_right_Zadd_map_mul_l : forall {T : Type} (c : Z) (f : T -> Z) (l : list T),
  fold_right Z.add 0 (map (fun x => c * f x) l) =
  c * fold_right Z.add 0 (map f l).
Proof.
  intros T c f l. induction l as [|a l' IH]; cbn; [lia | rewrite IH; ring].
Qed.

Local Lemma fold_right_Zadd_swap : forall {T1 T2 : Type} (f : T1 -> T2 -> Z) (l1 : list T1) (l2 : list T2),
  fold_right Z.add 0 (map (fun x => fold_right Z.add 0 (map (fun y => f x y) l2)) l1) =
  fold_right Z.add 0 (map (fun y => fold_right Z.add 0 (map (fun x => f x y) l1)) l2).
Proof.
  intros T1 T2 f l1. induction l1 as [|a l1' IH]; intros l2; cbn.
  - induction l2 as [|b l2' IH2]; cbn; lia.
  - rewrite IH. clear IH.
    rewrite <- fold_right_Zadd_map_add. reflexivity.
Qed.

Theorem trn_lora_exact_linearity : forall kp rank X W A B m n,
  trn_logical_dot kp X W m n +
  trn_logical_dot rank (fun m' r => trn_logical_dot kp X A m' r) B m n =
  trn_logical_dot kp X (fun k n' => W k n' + trn_logical_dot rank A B k n') m n.
Proof.
  intros kp rank X W A B m n.
  unfold trn_logical_dot.
  transitivity
    (fold_right Z.add 0 (map (fun k => X m k * W k n) (seq 0 kp)) +
     fold_right Z.add 0
       (map (fun k => X m k * fold_right Z.add 0 (map (fun r => A k r * B r n) (seq 0 rank)))
            (seq 0 kp))).
  - f_equal.
    transitivity
      (fold_right Z.add 0
         (map (fun r => fold_right Z.add 0 (map (fun k => X m k * A k r * B r n) (seq 0 kp)))
              (seq 0 rank))).
    + f_equal. apply map_ext. intro r.
      rewrite <- fold_right_Zadd_map_mul_r. reflexivity.
    + rewrite fold_right_Zadd_swap.
      f_equal. apply map_ext. intro k.
      rewrite <- fold_right_Zadd_map_mul_l.
      f_equal. apply map_ext. intro r. ring.
  - rewrite <- fold_right_Zadd_map_add.
    f_equal. apply map_ext. intro k. ring.
Qed.

(** *** 4c. Fused LoRA error envelope with intermediate BF16 quantization on [H = XA] *)

Theorem trn_lora_error_envelope :
  forall params native_overwrite native_accum steps final products
         (unit_scale eps_h u_bf16 eta_bf16 : Q)
         (h_hw h_ref h_bf16 b_col x_row w_col : list Q),
    trn_nc_matmul_bf16_conformance params native_overwrite native_accum ->
    trn_bf16_matmul_chain params native_overwrite native_accum steps final ->
    mma_chain_products bf16_mma_normal_spec steps = Some products ->
    (0 < unit_scale)%Q ->
    (0 <= eps_h)%Q ->
    (0 <= u_bf16)%Q ->
    length h_hw = length h_ref ->
    length h_bf16 = length h_ref ->
    length b_col = length h_ref ->
    Forall (fun p => (Qabs (fst p - snd p) <= eps_h)%Q) (combine h_hw h_ref) ->
    Forall (fun p => (Qabs (fst p - snd p) <= u_bf16 * Qabs (snd p) + eta_bf16)%Q) (combine h_bf16 h_hw) ->
    (inject_Z (mma_sum products) / unit_scale == q_dot h_bf16 b_col + q_dot x_row w_col)%Q ->
    exists final_units,
      floating_finite_units (mma_acc_format bf16_mma_normal_spec) final = Some final_units /\
      let y_hw := (inject_Z (mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units) / unit_scale)%Q in
      let y_ref := (q_dot x_row w_col + q_dot h_ref b_col)%Q in
      let mma_budget :=
        accumulation_error_budget (length steps * mma_rounding_allowances params)
          (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products) in
      (Qabs (y_hw - y_ref) <=
        inject_Z mma_budget / unit_scale +
        q_abs_weighted_sum b_col (q_fused_input_err_terms eps_h u_bf16 eta_bf16 h_ref))%Q.
Proof.
  intros params native_overwrite native_accum steps final products
         unit_scale eps_h u_bf16 eta_bf16 h_hw h_ref h_bf16 b_col x_row w_col
         Hconf Hchain Hprod Hunit Hepsh Hu Hlh Hlb Hlw Hherr Hbf Halign.
  destruct (trn_bf16_matmul_chain_error params native_overwrite native_accum steps final products
              Hconf Hchain Hprod) as [final_units [Hfin Hmma_z]].
  exists final_units. split; [exact Hfin|].
  cbn zeta.
  set (hw_z := mma_scale (mma_seed_scale bf16_mma_normal_spec) final_units).
  set (mma_budget :=
    accumulation_error_budget (length steps * mma_rounding_allowances params)
      (mma_denominator params) (mma_flush_noise params) (mma_abs_sum products)) in *.
  assert (Htri :
    (Qabs (inject_Z hw_z / unit_scale - (q_dot x_row w_col + q_dot h_ref b_col)) <=
     Qabs (inject_Z hw_z / unit_scale - (q_dot h_bf16 b_col + q_dot x_row w_col)) +
     Qabs (q_dot h_bf16 b_col - q_dot h_ref b_col))%Q).
  { setoid_replace (inject_Z hw_z / unit_scale - (q_dot x_row w_col + q_dot h_ref b_col))%Q
      with ((inject_Z hw_z / unit_scale - (q_dot h_bf16 b_col + q_dot x_row w_col)) +
            (q_dot h_bf16 b_col - q_dot h_ref b_col))%Q by ring.
    apply Qabs_triangle. }
  assert (Hmma_q :
    (Qabs (inject_Z hw_z / unit_scale - (q_dot h_bf16 b_col + q_dot x_row w_col)) <=
     inject_Z mma_budget / unit_scale)%Q).
  { rewrite <- Halign.
    assert (Hsub :
      (inject_Z hw_z / unit_scale - inject_Z (mma_sum products) / unit_scale ==
       inject_Z (hw_z - mma_sum products) * / unit_scale)%Q).
    { unfold Qdiv, Z.sub. rewrite inject_Z_plus, inject_Z_opp. ring. }
    rewrite Hsub, Qabs_Qmult, Qabs_inject_Z.
    assert (Hinv_pos : (0 < / unit_scale)%Q) by (apply Qinv_lt_0_compat; exact Hunit).
    rewrite (Qabs_pos (/ unit_scale)) by lra.
    unfold Qdiv. apply Qmult_le_compat_r; [|lra].
    rewrite <- Zle_Qle. exact Hmma_z. }
  pose proof (trn_q_dot_perturbation_bound eps_h u_bf16 eta_bf16 h_hw h_ref h_bf16 b_col
                Hepsh Hu Hlh Hlb Hlw Hherr Hbf) as Hdot.
  lra.
Qed.

End Pass4LowRankLoraFusion.

(** ** Negative Controls *)

Section NegativeControls.
Open Scope Z_scope.

(** (a) Colliding SBUF B-strip and A-block ranges in 8-bank pre-transposed GEMM
    are rejected by [trn_lifecycle_checkb]. *)
Theorem neg_gemm_8bank_sbuf_bstrip_collision_rejected :
  let b_strip_last := trn_full_part_rect 7168 1024 in
  let a_block_bad  := trn_full_part_rect 8064 256 in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpSbufAlloc 0%nat b_strip_last true;
      OpSbufAlloc 1%nat a_block_bad  true ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (b) Colliding PSUM bank overwrite in fused LoRA (using [OpPsumOverwrite 1]
    for [X^T @ W] instead of [OpPsumAccum 1] while bank 1 still holds undrained
    [H^T @ B]) is rejected by [trn_lifecycle_checkb]. *)
Theorem neg_lora_psum_bank_overwrite_collision_rejected :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpPsumOverwrite 1;
      OpPsumOverwrite 1;
      OpPsumDrain 1 TrnVector TrnOpTensorCopy ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (c) Out-of-domain SiLU input ([|g| = 17 > 16]) is strictly outside
    [trn1_lut_params TrnActSilu]. *)
Theorem neg_silu_out_of_domain_rejected :
  ~ trn_in_domain_q (trn1_lut_params TrnActSilu) 17 1 /\
  ~ trn_in_domain_q (trn1_lut_params TrnActSilu) (-17) 1.
Proof.
  split; intros [_ [_ [_ [Hlo Hhi]]]];
    cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den] in *; lia.
Qed.

End NegativeControls.

(** ** Pass 8: [trn.sbuf_ssa_unpin] — Derived SBUF Capacity-Erasure Proofs *)

Section Pass8SbufSsaUnpin.
Open Scope Z_scope.

(** Per-partition and total on-chip SBUF capacity (in bytes) for each NeuronCore
    generation: 24 MiB (128 x 192 KiB) on [TrnNCv2] and 28 MiB (128 x 224 KiB)
    on [TrnNCv3]. *)
Definition trn_sbuf_part_bytes (gen : trn_nc_gen) : Z :=
  match gen with
  | TrnNCv2 => 196608
  | TrnNCv3 => 229376
  end.

Definition trn_sbuf_bytes (gen : trn_nc_gen) : Z :=
  trn_sbuf_partitions * trn_sbuf_part_bytes gen.

Definition sbuf_rect_area (r : trn_sbuf_rect) : Z :=
  sbuf_p_len r * sbuf_f_byte_len r.

Fixpoint sbuf_live_bytes (live : list (nat * trn_sbuf_rect * bool)) : Z :=
  match live with
  | [] => 0
  | (_, r, _) :: rest => sbuf_rect_area r + sbuf_live_bytes rest
  end.

(** Shape-only (address-erased) SBUF allocation view emitted when
    [tkc_sbuf_ssa_unpin = true]. *)
Record trn_sbuf_shape : Type := mk_trn_sbuf_shape {
  sbuf_shape_p_len : Z;
  sbuf_shape_f_byte_len : Z
}.

Definition trn_sbuf_rect_erase_addr (r : trn_sbuf_rect) : trn_sbuf_shape :=
  {| sbuf_shape_p_len := sbuf_p_len r;
     sbuf_shape_f_byte_len := sbuf_f_byte_len r |}.

Inductive trn_ssa_unpinned_op : Type :=
| UOpSbufAlloc (id : nat) (sh : trn_sbuf_shape) (zeroed : bool)
| UOpSbufZero (id : nat)
| UOpSbufFree (id : nat)
| UOpPsumOverwrite (b : Z)
| UOpPsumAccum (b : Z)
| UOpPsumDrain (b : Z) (eng : trn_engine) (op : trn_port_op).

Definition trn_op_erase_sbuf_addr (op : trn_lifecycle_op) : trn_ssa_unpinned_op :=
  match op with
  | OpSbufAlloc id r zeroed => UOpSbufAlloc id (trn_sbuf_rect_erase_addr r) zeroed
  | OpSbufZero id => UOpSbufZero id
  | OpSbufFree id => UOpSbufFree id
  | OpPsumOverwrite b => UOpPsumOverwrite b
  | OpPsumAccum b => UOpPsumAccum b
  | OpPsumDrain b eng pop => UOpPsumDrain b eng pop
  end.

Definition trn_trace_erase_sbuf_addr (ops : list trn_lifecycle_op) : list trn_ssa_unpinned_op :=
  map trn_op_erase_sbuf_addr ops.

Definition trn_sbuf_ssa_capacity_feasible (gen : trn_nc_gen) (uops : list trn_ssa_unpinned_op) : Prop :=
  exists ops st',
    trn_trace_erase_sbuf_addr ops = uops /\
    trn_lifecycle_run gen (trn_sbuf_part_bytes gen) trn_lifecycle_init ops = Some st' /\
    trn_lifecycle_inv (trn_sbuf_part_bytes gen) st' /\
    sbuf_live_bytes (tls_sbuf_live st') <= trn_sbuf_bytes gen /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).

(** *** 1D Disjoint-Interval Sum Bound *)

Local Definition iv_disj (u v : Z * Z) : Prop :=
  fst u + snd u <= fst v \/ fst v + snd v <= fst u.

Local Lemma iv_disj_sym : forall u v, iv_disj u v -> iv_disj v u.
Proof.
  intros [a1 l1] [a2 l2] [H|H]; unfold iv_disj; cbn in *; lia.
Qed.

Local Fixpoint iv_len_sum (ivs : list (Z * Z)) : Z :=
  match ivs with
  | [] => 0
  | (_, l) :: rest => l + iv_len_sum rest
  end.

Local Lemma extract_min_interval : forall (x : Z * Z) (xs : list (Z * Z)),
  exists m rest,
    length rest = length xs /\
    iv_len_sum (x :: xs) = snd m + iv_len_sum rest /\
    In m (x :: xs) /\
    (forall z, In z (x :: xs) -> fst m <= fst z) /\
    (forall z, In z rest -> In z (x :: xs)) /\
    (ForallOrdPairs iv_disj (x :: xs) -> Forall (iv_disj m) rest /\ ForallOrdPairs iv_disj rest).
Proof.
  intros x xs. revert x.
  induction xs as [|y ys IH]; intro x.
  - exists x, []. destruct x as [ax lx].
    split; [reflexivity|].
    split; [cbn; lia|].
    split; [left; reflexivity|].
    split; [intros z [<-|[]]; cbn; lia|].
    split; [intros z []|].
    intros _. split; constructor.
  - destruct (IH y) as [m' [rest' [Hlen [Hsum [Hin_m' [Hmin_m' [Hsub' Hord']]]]]]].
    destruct (fst x <=? fst m') eqn:Hcmp.
    + apply Z.leb_le in Hcmp.
      exists x, (y :: ys).
      split; [reflexivity|].
      split; [destruct x as [ax lx]; cbn; lia|].
      split; [left; reflexivity|].
      split; [intros z [<-|Hz]; [lia | specialize (Hmin_m' z Hz); lia]|].
      split; [intros z Hz; right; exact Hz|].
      intros Hord. inversion Hord; subst. split; assumption.
    + apply Z.leb_gt in Hcmp.
      exists m', (x :: rest').
      split; [cbn; lia|].
      split; [destruct x as [ax lx]; cbn in *; lia|].
      split; [right; exact Hin_m'|].
      split; [intros z [<-|Hz]; [lia | apply Hmin_m'; exact Hz]|].
      split; [intros z [<-|Hz]; [left; reflexivity | right; apply Hsub'; exact Hz]|].
      intros Hord. inversion Hord as [|? ? Hx_all Hys_ord]; subst.
      destruct (Hord' Hys_ord) as [Hm'_rest Hrest_ord].
      split.
      * constructor; [|exact Hm'_rest].
        apply iv_disj_sym. eapply Forall_forall in Hx_all; eassumption.
      * constructor; [|exact Hrest_ord].
        apply Forall_forall. intros z Hz.
        eapply Forall_forall in Hx_all; [exact Hx_all | apply Hsub'; exact Hz].
Qed.

Local Lemma iv_len_sum_le_aux : forall n (ivs : list (Z * Z)) lo hi,
  length ivs = n ->
  lo <= hi ->
  Forall (fun u => lo <= fst u /\ 0 < snd u /\ fst u + snd u <= hi) ivs ->
  ForallOrdPairs iv_disj ivs ->
  iv_len_sum ivs <= hi - lo.
Proof.
  induction n as [|n IH]; intros [|x xs] lo hi Hlen Hlohi Hval Hord;
    cbn [length] in Hlen; try discriminate.
  - cbn. lia.
  - injection Hlen as Hlen.
    destruct (extract_min_interval x xs) as [m [rest [Hrlen [Hsum [Hin_m [Hmin [Hsub Hord_m]]]]]]].
    destruct (Hord_m Hord) as [Hm_disj Hrest_ord].
    assert (Hm_val : lo <= fst m /\ 0 < snd m /\ fst m + snd m <= hi).
    { eapply Forall_forall in Hval; eassumption. }
    assert (Hrest_val : Forall (fun u => fst m + snd m <= fst u /\ 0 < snd u /\ fst u + snd u <= hi) rest).
    { apply Forall_forall. intros u Hu.
      assert (Hu_in : In u (x :: xs)) by (apply Hsub; exact Hu).
      assert (Hu_v : lo <= fst u /\ 0 < snd u /\ fst u + snd u <= hi).
      { eapply Forall_forall in Hval; eassumption. }
      assert (Hu_min : fst m <= fst u) by (apply Hmin; exact Hu_in).
      assert (Hu_disj : iv_disj m u) by (eapply Forall_forall in Hm_disj; eassumption).
      unfold iv_disj in Hu_disj. lia. }
    pose proof (IH rest (fst m + snd m) hi ltac:(lia) ltac:(lia) Hrest_val Hrest_ord) as Hrec.
    lia.
Qed.

(** *** 2D SBUF Partition-Slice Projection & Total Live Footprint Bound *)

Local Definition rect_slice_at_p (p : Z) (live : list (nat * trn_sbuf_rect * bool)) : list (Z * Z) :=
  flat_map (fun entry =>
    match entry with
    | (_, r, _) =>
        if (sbuf_p_start r <=? p) && (p <? sbuf_p_start r + sbuf_p_len r)
        then [(sbuf_f_byte_start r, sbuf_f_byte_len r)]
        else []
    end) live.

Local Lemma rect_slice_at_p_valid : forall p sbuf_part_bytes live,
  Forall (fun entry => match entry with (_, r, _) => trn_sbuf_rect_validb sbuf_part_bytes r = true end) live ->
  Forall (fun u => 0 <= fst u /\ 0 < snd u /\ fst u + snd u <= sbuf_part_bytes) (rect_slice_at_p p live).
Proof.
  intros p sbuf_part_bytes live Hval.
  induction Hval as [|[[id r] z] rest Hr Hrest IH]; cbn; [constructor|].
  destruct ((sbuf_p_start r <=? p) && (p <? sbuf_p_start r + sbuf_p_len r)); cbn; [|exact IH].
  constructor; [|exact IH].
  unfold trn_sbuf_rect_validb in Hr.
  repeat rewrite Bool.andb_true_iff in Hr.
  repeat rewrite Z.leb_le in Hr.
  repeat rewrite Z.ltb_lt in Hr.
  cbn. lia.
Qed.

Local Lemma rect_slice_at_p_disjoint : forall p live,
  ForallOrdPairs
    (fun e1 e2 => match e1, e2 with (i1, r1, _), (i2, r2, _) => i1 <> i2 /\ sbuf_rect_disjointb r1 r2 = true end)
    live ->
  ForallOrdPairs iv_disj (rect_slice_at_p p live).
Proof.
  intros p live Hord.
  induction Hord as [|[[i1 r1] z1] rest Hall Hord IH]; cbn; [constructor|].
  destruct ((sbuf_p_start r1 <=? p) && (p <? sbuf_p_start r1 + sbuf_p_len r1)) eqn:Hp1; cbn; [|exact IH].
  constructor; [|exact IH].
  apply Bool.andb_true_iff in Hp1 as [Hp1a Hp1b].
  apply Z.leb_le in Hp1a. apply Z.ltb_lt in Hp1b.
  apply Forall_forall. intros u Hu.
  unfold rect_slice_at_p in Hu.
  apply in_flat_map in Hu as [[[i2 r2] z2] [Hin2 Hu2]].
  destruct ((sbuf_p_start r2 <=? p) && (p <? sbuf_p_start r2 + sbuf_p_len r2)) eqn:Hp2; [|contradiction].
  apply Bool.andb_true_iff in Hp2 as [Hp2a Hp2b].
  apply Z.leb_le in Hp2a. apply Z.ltb_lt in Hp2b.
  cbn in Hu2. destruct Hu2 as [<-|[]].
  assert (Hpair : i1 <> i2 /\ sbuf_rect_disjointb r1 r2 = true).
  { rewrite Forall_forall in Hall. exact (Hall (i2, r2, z2) Hin2). }
  destruct Hpair as [_ Hdisj].
  unfold sbuf_rect_disjointb in Hdisj.
  repeat rewrite Bool.orb_true_iff in Hdisj.
  repeat rewrite Z.leb_le in Hdisj.
  unfold iv_disj; cbn. lia.
Qed.

Local Lemma rect_slice_at_p_sum_le : forall p sbuf_part_bytes st,
  0 <= sbuf_part_bytes ->
  trn_lifecycle_inv sbuf_part_bytes st ->
  iv_len_sum (rect_slice_at_p p (tls_sbuf_live st)) <= sbuf_part_bytes.
Proof.
  intros p sbuf_part_bytes st Hpart [Hval Hord].
  pose proof (iv_len_sum_le_aux (length (rect_slice_at_p p (tls_sbuf_live st)))
                (rect_slice_at_p p (tls_sbuf_live st)) 0 sbuf_part_bytes eq_refl Hpart
                (rect_slice_at_p_valid p sbuf_part_bytes (tls_sbuf_live st) Hval)
                (rect_slice_at_p_disjoint p (tls_sbuf_live st) Hord)) as Hle.
  lia.
Qed.

Local Lemma rect_p_indicator_sum : forall len start p0 plen flen,
  0 <= plen ->
  Z.of_nat start <= p0 ->
  p0 + plen <= Z.of_nat (start + len) ->
  fold_right Z.add 0
    (map (fun p => if (p0 <=? Z.of_nat p) && (Z.of_nat p <? p0 + plen) then flen else 0)
         (seq start len)) = plen * flen.
Proof.
  induction len as [|len IH]; intros start p0 plen flen Hplen Hlo Hhi; cbn [seq map fold_right].
  - assert (plen = 0) by lia. subst. ring.
  - destruct (Z.eq_dec (Z.of_nat start) p0) as [Heq|Hneq].
    + destruct (Z.eq_dec plen 0) as [Hz|Hnz].
      * subst plen.
        destruct ((p0 <=? Z.of_nat start) && (Z.of_nat start <? p0 + 0)) eqn:E.
        -- apply Bool.andb_true_iff in E as [E1 E2]. apply Z.leb_le in E1. apply Z.ltb_lt in E2. lia.
        -- assert (Htail :
             fold_right Z.add 0
               (map (fun p => if (p0 <=? Z.of_nat p) && (Z.of_nat p <? p0 + 0) then flen else 0)
                    (seq (S start) len)) = 0).
           { clear IH.
             assert (Hall0 : forall q, In q (seq (S start) len) ->
               (if (p0 <=? Z.of_nat q) && (Z.of_nat q <? p0 + 0) then flen else 0) = 0).
             { intros q Hq. destruct ((p0 <=? Z.of_nat q) && (Z.of_nat q <? p0 + 0)) eqn:Eq; [|reflexivity].
               apply Bool.andb_true_iff in Eq as [Eq1 Eq2]. apply Z.leb_le in Eq1. apply Z.ltb_lt in Eq2. lia. }
             induction (seq (S start) len) as [|a t IHt]; cbn; [reflexivity|].
             rewrite (Hall0 a (or_introl eq_refl)), Z.add_0_l.
             apply IHt. intros q Hq. apply Hall0. right. exact Hq. }
           rewrite Htail. ring.
      * assert (E : (p0 <=? Z.of_nat start) && (Z.of_nat start <? p0 + plen) = true).
        { apply Bool.andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
        rewrite E.
        replace (map (fun p => if (p0 <=? Z.of_nat p) && (Z.of_nat p <? p0 + plen) then flen else 0)
                     (seq (S start) len))
          with (map (fun p => if (p0 + 1 <=? Z.of_nat p) && (Z.of_nat p <? (p0 + 1) + (plen - 1)) then flen else 0)
                    (seq (S start) len)).
        -- rewrite (IH (S start) (p0 + 1) (plen - 1) flen ltac:(lia) ltac:(lia) ltac:(lia)). ring.
        -- apply map_ext_in. intros q Hq. apply in_seq in Hq.
           destruct ((p0 + 1 <=? Z.of_nat q) && (Z.of_nat q <? p0 + 1 + (plen - 1))) eqn:E1;
           destruct ((p0 <=? Z.of_nat q) && (Z.of_nat q <? p0 + plen)) eqn:E2; try reflexivity.
           ++ apply Bool.andb_true_iff in E1 as [A1 B1]. apply Bool.andb_false_iff in E2 as [A2|B2];
              [apply Z.leb_gt in A2 | apply Z.ltb_ge in B2]; apply Z.leb_le in A1; apply Z.ltb_lt in B1; lia.
           ++ apply Bool.andb_true_iff in E2 as [A2 B2]. apply Bool.andb_false_iff in E1 as [A1|B1];
              [apply Z.leb_gt in A1 | apply Z.ltb_ge in B1]; apply Z.leb_le in A2; apply Z.ltb_lt in B2; lia.
    + assert (E : (p0 <=? Z.of_nat start) && (Z.of_nat start <? p0 + plen) = false).
      { apply Bool.andb_false_iff. left. apply Z.leb_gt. lia. }
      rewrite E, Z.add_0_l.
      apply (IH (S start) p0 plen flen Hplen ltac:(lia) ltac:(lia)).
Qed.

Local Lemma fold_right_Zadd_map_add_local : forall A (f g : A -> Z) l,
  fold_right Z.add 0 (map (fun x => f x + g x) l) =
  fold_right Z.add 0 (map f l) + fold_right Z.add 0 (map g l).
Proof.
  intros A f g l. induction l as [|a l IH]; cbn; [lia | rewrite IH; lia].
Qed.

Local Lemma fold_right_Zadd_map_le : forall A (f : A -> Z) (c : Z) l,
  (forall x, In x l -> f x <= c) ->
  fold_right Z.add 0 (map f l) <= Z.of_nat (length l) * c.
Proof.
  intros A f c l. induction l as [|a l IH]; intro Hle; cbn [length map fold_right].
  - lia.
  - assert (Ha : f a <= c) by (apply Hle; left; reflexivity).
    assert (Hl : fold_right Z.add 0 (map f l) <= Z.of_nat (length l) * c).
    { apply IH. intros x Hx. apply Hle. right. exact Hx. }
    rewrite Nat2Z.inj_succ. lia.
Qed.

Local Lemma sbuf_live_bytes_eq_partition_sum : forall sbuf_part_bytes live,
  Forall (fun entry => match entry with (_, r, _) => trn_sbuf_rect_validb sbuf_part_bytes r = true end) live ->
  sbuf_live_bytes live =
  fold_right Z.add 0 (map (fun p => iv_len_sum (rect_slice_at_p (Z.of_nat p) live)) (seq 0 128%nat)).
Proof.
  intros sbuf_part_bytes live Hval.
  induction Hval as [|[[id r] z] rest Hr Hrest IH].
  - cbn [sbuf_live_bytes rect_slice_at_p flat_map iv_len_sum].
    transitivity (fold_right Z.add 0 (map (fun _ : nat => 0) (seq 0 128%nat))).
    + vm_compute. reflexivity.
    + reflexivity.
  - cbn [sbuf_live_bytes].
    rewrite IH.
    assert (Hstep :
      map (fun p => iv_len_sum (rect_slice_at_p (Z.of_nat p) ((id, r, z) :: rest))) (seq 0 128%nat) =
      map (fun p =>
             (if (sbuf_p_start r <=? Z.of_nat p) && (Z.of_nat p <? sbuf_p_start r + sbuf_p_len r)
              then sbuf_f_byte_len r else 0) +
             iv_len_sum (rect_slice_at_p (Z.of_nat p) rest)) (seq 0 128%nat)).
    { apply map_ext. intro p. unfold rect_slice_at_p. cbn [flat_map].
      destruct ((sbuf_p_start r <=? Z.of_nat p) && (Z.of_nat p <? sbuf_p_start r + sbuf_p_len r));
        cbn [app iv_len_sum]; lia. }
    rewrite Hstep, fold_right_Zadd_map_add_local.
    f_equal. unfold sbuf_rect_area.
    unfold trn_sbuf_rect_validb, trn_sbuf_partitions in Hr.
    repeat rewrite Bool.andb_true_iff in Hr.
    repeat rewrite Z.leb_le in Hr.
    repeat rewrite Z.ltb_lt in Hr.
    symmetry. apply (rect_p_indicator_sum 128%nat 0%nat (sbuf_p_start r) (sbuf_p_len r) (sbuf_f_byte_len r));
      lia.
Qed.

Theorem trn_lifecycle_inv_live_bytes_bounded : forall sbuf_part_bytes st,
  0 <= sbuf_part_bytes ->
  trn_lifecycle_inv sbuf_part_bytes st ->
  (forall id r z, In (id, r, z) (tls_sbuf_live st) ->
     0 <= sbuf_p_start r /\ 0 < sbuf_p_len r /\
     sbuf_p_start r + sbuf_p_len r <= trn_sbuf_partitions /\
     0 <= sbuf_f_byte_start r /\ 0 < sbuf_f_byte_len r /\
     sbuf_f_byte_start r + sbuf_f_byte_len r <= sbuf_part_bytes /\
     sbuf_rect_area r <= trn_sbuf_partitions * sbuf_part_bytes) /\
  sbuf_live_bytes (tls_sbuf_live st) <= trn_sbuf_partitions * sbuf_part_bytes.
Proof.
  intros sbuf_part_bytes st Hpart Hinv.
  destruct Hinv as [Hval Hord].
  split.
  - intros id r z Hin.
    assert (Hr : trn_sbuf_rect_validb sbuf_part_bytes r = true).
    { rewrite Forall_forall in Hval. exact (Hval (id, r, z) Hin). }
    unfold trn_sbuf_rect_validb in Hr.
    repeat rewrite Bool.andb_true_iff in Hr.
    repeat rewrite Z.leb_le in Hr.
    repeat rewrite Z.ltb_lt in Hr.
    unfold sbuf_rect_area.
    repeat split; try lia.
    apply Z.mul_le_mono_nonneg; lia.
  - rewrite (sbuf_live_bytes_eq_partition_sum sbuf_part_bytes (tls_sbuf_live st) Hval).
    pose proof (fold_right_Zadd_map_le nat
      (fun p => iv_len_sum (rect_slice_at_p (Z.of_nat p) (tls_sbuf_live st)))
      sbuf_part_bytes (seq 0 128%nat)) as Hbound.
    rewrite length_seq in Hbound.
    change (Z.of_nat 128) with trn_sbuf_partitions in Hbound.
    apply Hbound. intros p _.
    apply rect_slice_at_p_sum_le; [exact Hpart | split; assumption].
Qed.

(** *** Main Derived Capacity-Erasure Theorems *)

Theorem trn_sbuf_ssa_unpin_capacity_sound : forall gen ops,
  trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init ops = true ->
  exists st',
    trn_lifecycle_run gen (trn_sbuf_part_bytes gen) trn_lifecycle_init ops = Some st' /\
    trn_lifecycle_inv (trn_sbuf_part_bytes gen) st' /\
    (forall id r z, In (id, r, z) (tls_sbuf_live st') ->
       0 <= sbuf_p_start r /\ 0 < sbuf_p_len r /\
       sbuf_p_start r + sbuf_p_len r <= trn_sbuf_partitions /\
       0 <= sbuf_f_byte_start r /\ 0 < sbuf_f_byte_len r /\
       sbuf_f_byte_start r + sbuf_f_byte_len r <= trn_sbuf_part_bytes gen /\
       sbuf_rect_area r <= trn_sbuf_bytes gen) /\
    sbuf_live_bytes (tls_sbuf_live st') <= trn_sbuf_bytes gen /\
    (forall b, trn_psum_bank_validb b = true -> tls_psum_banks st' b = PsumEmpty).
Proof.
  intros gen ops Hchk.
  destruct (trn_lifecycle_checkb_sound gen (trn_sbuf_part_bytes gen) ops Hchk)
    as [st' [Hrun [Hinv Hempty]]].
  assert (Hpart_nn : 0 <= trn_sbuf_part_bytes gen) by (destruct gen; cbn; lia).
  destruct (trn_lifecycle_inv_live_bytes_bounded (trn_sbuf_part_bytes gen) st' Hpart_nn Hinv)
    as [Hrects Htot].
  exists st'. unfold trn_sbuf_bytes.
  split; [exact Hrun|].
  split; [exact Hinv|].
  split; [exact Hrects|].
  split; [exact Htot|].
  exact Hempty.
Qed.

Theorem trn_sbuf_ssa_unpin_preserves_semantics : forall gen ops,
  trn_lifecycle_checkb gen (trn_sbuf_part_bytes gen) trn_lifecycle_init ops = true ->
  trn_sbuf_ssa_capacity_feasible gen (trn_trace_erase_sbuf_addr ops).
Proof.
  intros gen ops Hchk.
  destruct (trn_sbuf_ssa_unpin_capacity_sound gen ops Hchk)
    as [st' [Hrun [Hinv [_ [Htot Hempty]]]]].
  exists ops, st'.
  split; [reflexivity|].
  split; [exact Hrun|].
  split; [exact Hinv|].
  split; [exact Htot|].
  exact Hempty.
Qed.

Theorem trn_sbuf_ssa_unpin_valid_on_trn2 : forall ops,
  trn_lifecycle_checkb TrnNCv2 (trn_sbuf_part_bytes TrnNCv2) trn_lifecycle_init ops = true ->
  trn_sbuf_ssa_capacity_feasible TrnNCv2 (trn_trace_erase_sbuf_addr ops) /\
  trn_sbuf_ssa_capacity_feasible TrnNCv3 (trn_trace_erase_sbuf_addr ops).
Proof.
  intros ops Hchk2.
  split.
  - apply trn_sbuf_ssa_unpin_preserves_semantics. exact Hchk2.
  - apply trn_sbuf_ssa_unpin_preserves_semantics.
    cbn [trn_sbuf_part_bytes] in *.
    apply trn1_valid_lifecycle_valid_on_trn2. exact Hchk2.
Qed.

End Pass8SbufSsaUnpin.
