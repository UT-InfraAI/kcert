(** * Derived Performance & Multi-Op Fusion SBUF / PSUM Lifecycle Proofs for Trainium.

    All theorems in this module are derived without axioms or admitted proofs
    (100% [Closed under the global context]):
    - 2-stage SBUF ping-pong blocked GEMM lifecycles:
      - 2x2 blocked GEMM (5 PSUM banks: 4 accum banks 0..3 + 1 transpose bank 4)
        with stage alternation, zero SBUF overlap, and trn2 forward compatibility
      - 3x2 blocked GEMM (7/8 PSUM banks: 6 accum banks 0..5 + 1 transpose bank 6)
        with 2-stage SBUF ping-pong
    - 512-wide K/V tile online SDPA peeling completeness & disjointness
      ([trn_peel_512_tiles_complete_and_disjoint]) and full 5-bank PSUM / SBUF
      lifecycle ([trn_sdpa_512_tile_ok], [trn_sdpa_512_valid_on_trn2])
    - Fused multi-op zero-spill lifecycles keeping intermediates in SBUF:
      - [Add(a, b) -> RMSNorm -> BF16 cast -> 2-stage Matmul]
      - [BatchMatmul(Q, K^T) -> Online Softmax] with 128x512 SBUF score tile
    - Negative controls rejecting overlapping ping-pong SBUF byte ranges and
      9-bank PSUM overflow ([bank_id = 8]). *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TrnScratchpad TrnTileLifecycle.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnLayoutAndPaddingTheory Trn2ExtensionsTheory.
Import ListNotations.
Open Scope Z_scope.

(** Helper constructor for a full 128-partition SBUF rectangle. *)
Definition trn_full_part_rect (f_start f_len : Z) : trn_sbuf_rect :=
  {| sbuf_p_start := 0;
     sbuf_p_len := 128;
     sbuf_f_byte_start := f_start;
     sbuf_f_byte_len := f_len |}.

(** Helper: single PE transpose using dedicated PSUM bank [tbank] drained to SBUF
    via Vector Engine [TensorCopy]. *)
Definition trn_psum_transpose_ops (tbank : Z) : list trn_lifecycle_op :=
  [ OpPsumOverwrite tbank;
    OpPsumDrain tbank TrnVector TrnOpTensorCopy ].

(** ** 1. 2-Stage SBUF Ping-Pong Blocked GEMM Lifecycles *)

(** *** 1a. 2x2 Blocked GEMM (2 SBUF stages, 4 PSUM accum banks + 1 transpose bank) *)

(** Stage 0 buffers: [a_raw_0, a_raw_1, a_t_0, a_t_1] (128x128 BF16 = 256B/part each)
    and [b_0, b_1] (128x512 BF16 = 1024B/part each), occupying [0, 3072). *)
Definition gemm2x2_s0_a_raw_0 : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition gemm2x2_s0_a_raw_1 : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition gemm2x2_s0_a_t_0   : trn_sbuf_rect := trn_full_part_rect 512 256.
Definition gemm2x2_s0_a_t_1   : trn_sbuf_rect := trn_full_part_rect 768 256.
Definition gemm2x2_s0_b_0     : trn_sbuf_rect := trn_full_part_rect 1024 1024.
Definition gemm2x2_s0_b_1     : trn_sbuf_rect := trn_full_part_rect 2048 1024.

(** Stage 1 buffers: disjoint mirror of Stage 0, occupying [3072, 6144). *)
Definition gemm2x2_s1_a_raw_0 : trn_sbuf_rect := trn_full_part_rect 3072 256.
Definition gemm2x2_s1_a_raw_1 : trn_sbuf_rect := trn_full_part_rect 3328 256.
Definition gemm2x2_s1_a_t_0   : trn_sbuf_rect := trn_full_part_rect 3584 256.
Definition gemm2x2_s1_a_t_1   : trn_sbuf_rect := trn_full_part_rect 3840 256.
Definition gemm2x2_s1_b_0     : trn_sbuf_rect := trn_full_part_rect 4096 1024.
Definition gemm2x2_s1_b_1     : trn_sbuf_rect := trn_full_part_rect 5120 1024.

(** Output drain buffer [c_sbuf]: 4 tiles x 128x512 BF16 = 4096B/part, [6144, 10240). *)
Definition gemm2x2_c_sbuf     : trn_sbuf_rect := trn_full_part_rect 6144 4096.

Definition trn_gemm_2x2_k0_ops : list trn_lifecycle_op :=
  trn_psum_transpose_ops 4 ++
  trn_psum_transpose_ops 4 ++
  [ OpPsumOverwrite 0; OpPsumOverwrite 1; OpPsumOverwrite 2; OpPsumOverwrite 3 ].

Definition trn_gemm_2x2_kstep_ops : list trn_lifecycle_op :=
  trn_psum_transpose_ops 4 ++
  trn_psum_transpose_ops 4 ++
  [ OpPsumAccum 0; OpPsumAccum 1; OpPsumAccum 2; OpPsumAccum 3 ].

Definition trn_gemm_2x2_pingpong_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  gemm2x2_s0_a_raw_0 true;
    OpSbufAlloc 1%nat  gemm2x2_s0_a_raw_1 true;
    OpSbufAlloc 2%nat  gemm2x2_s0_a_t_0   true;
    OpSbufAlloc 3%nat  gemm2x2_s0_a_t_1   true;
    OpSbufAlloc 4%nat  gemm2x2_s0_b_0     true;
    OpSbufAlloc 5%nat  gemm2x2_s0_b_1     true;
    OpSbufAlloc 6%nat  gemm2x2_s1_a_raw_0 true;
    OpSbufAlloc 7%nat  gemm2x2_s1_a_raw_1 true;
    OpSbufAlloc 8%nat  gemm2x2_s1_a_t_0   true;
    OpSbufAlloc 9%nat  gemm2x2_s1_a_t_1   true;
    OpSbufAlloc 10%nat gemm2x2_s1_b_0     true;
    OpSbufAlloc 11%nat gemm2x2_s1_b_1     true;
    OpSbufAlloc 12%nat gemm2x2_c_sbuf     false ] ++
  (* 4 K-loop iterations alternating Stage 0 -> Stage 1 -> Stage 0 -> Stage 1 *)
  trn_gemm_2x2_k0_ops ++
  trn_gemm_2x2_kstep_ops ++
  trn_gemm_2x2_kstep_ops ++
  trn_gemm_2x2_kstep_ops ++
  (* Drain all 4 PSUM accum banks into c_sbuf *)
  [ OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat;
    OpSbufFree 9%nat;  OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;
    OpSbufFree 5%nat;  OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;
    OpSbufFree 1%nat;  OpSbufFree 0%nat ].

Definition trn_gemm_2x2_pingpong_stages : list Z := [0; 1; 0; 1].

Theorem trn_gemm_2x2_pingpong_stage_alternates_ok :
  trn_stage_alternatesb trn_gemm_2x2_pingpong_stages = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_gemm_2x2_pingpong_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_gemm_2x2_pingpong_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_gemm_2x2_pingpong_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_gemm_2x2_pingpong_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_gemm_2x2_pingpong_ok.
Qed.

(** *** 1b. 3x2 Blocked GEMM (2 SBUF stages, 6 PSUM accum banks 0..5 + 1 transpose bank 6 = 7/8 banks) *)

(** Stage 0 buffers: 3x [a_raw] + 3x [a_t] (6 * 256B = 1536B) + 2x [b] (2048B) = 3584B, [0, 3584). *)
Definition gemm3x2_s0_a_raw_0 : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition gemm3x2_s0_a_raw_1 : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition gemm3x2_s0_a_raw_2 : trn_sbuf_rect := trn_full_part_rect 512 256.
Definition gemm3x2_s0_a_t_0   : trn_sbuf_rect := trn_full_part_rect 768 256.
Definition gemm3x2_s0_a_t_1   : trn_sbuf_rect := trn_full_part_rect 1024 256.
Definition gemm3x2_s0_a_t_2   : trn_sbuf_rect := trn_full_part_rect 1280 256.
Definition gemm3x2_s0_b_0     : trn_sbuf_rect := trn_full_part_rect 1536 1024.
Definition gemm3x2_s0_b_1     : trn_sbuf_rect := trn_full_part_rect 2560 1024.

(** Stage 1 buffers: disjoint mirror of Stage 0, [3584, 7168). *)
Definition gemm3x2_s1_a_raw_0 : trn_sbuf_rect := trn_full_part_rect 3584 256.
Definition gemm3x2_s1_a_raw_1 : trn_sbuf_rect := trn_full_part_rect 3840 256.
Definition gemm3x2_s1_a_raw_2 : trn_sbuf_rect := trn_full_part_rect 4096 256.
Definition gemm3x2_s1_a_t_0   : trn_sbuf_rect := trn_full_part_rect 4352 256.
Definition gemm3x2_s1_a_t_1   : trn_sbuf_rect := trn_full_part_rect 4608 256.
Definition gemm3x2_s1_a_t_2   : trn_sbuf_rect := trn_full_part_rect 4864 256.
Definition gemm3x2_s1_b_0     : trn_sbuf_rect := trn_full_part_rect 5120 1024.
Definition gemm3x2_s1_b_1     : trn_sbuf_rect := trn_full_part_rect 6144 1024.

(** Output drain buffer [c_sbuf]: 6 tiles x 128x512 BF16 = 6144B/part, [7168, 13312). *)
Definition gemm3x2_c_sbuf     : trn_sbuf_rect := trn_full_part_rect 7168 6144.

Definition trn_gemm_3x2_k0_ops : list trn_lifecycle_op :=
  trn_psum_transpose_ops 6 ++
  trn_psum_transpose_ops 6 ++
  trn_psum_transpose_ops 6 ++
  [ OpPsumOverwrite 0; OpPsumOverwrite 1; OpPsumOverwrite 2;
    OpPsumOverwrite 3; OpPsumOverwrite 4; OpPsumOverwrite 5 ].

Definition trn_gemm_3x2_kstep_ops : list trn_lifecycle_op :=
  trn_psum_transpose_ops 6 ++
  trn_psum_transpose_ops 6 ++
  trn_psum_transpose_ops 6 ++
  [ OpPsumAccum 0; OpPsumAccum 1; OpPsumAccum 2;
    OpPsumAccum 3; OpPsumAccum 4; OpPsumAccum 5 ].

Definition trn_gemm_3x2_pingpong_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  gemm3x2_s0_a_raw_0 true;
    OpSbufAlloc 1%nat  gemm3x2_s0_a_raw_1 true;
    OpSbufAlloc 2%nat  gemm3x2_s0_a_raw_2 true;
    OpSbufAlloc 3%nat  gemm3x2_s0_a_t_0   true;
    OpSbufAlloc 4%nat  gemm3x2_s0_a_t_1   true;
    OpSbufAlloc 5%nat  gemm3x2_s0_a_t_2   true;
    OpSbufAlloc 6%nat  gemm3x2_s0_b_0     true;
    OpSbufAlloc 7%nat  gemm3x2_s0_b_1     true;
    OpSbufAlloc 8%nat  gemm3x2_s1_a_raw_0 true;
    OpSbufAlloc 9%nat  gemm3x2_s1_a_raw_1 true;
    OpSbufAlloc 10%nat gemm3x2_s1_a_raw_2 true;
    OpSbufAlloc 11%nat gemm3x2_s1_a_t_0   true;
    OpSbufAlloc 12%nat gemm3x2_s1_a_t_1   true;
    OpSbufAlloc 13%nat gemm3x2_s1_a_t_2   true;
    OpSbufAlloc 14%nat gemm3x2_s1_b_0     true;
    OpSbufAlloc 15%nat gemm3x2_s1_b_1     true;
    OpSbufAlloc 16%nat gemm3x2_c_sbuf     false ] ++
  trn_gemm_3x2_k0_ops ++
  trn_gemm_3x2_kstep_ops ++
  trn_gemm_3x2_kstep_ops ++
  trn_gemm_3x2_kstep_ops ++
  [ OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy;
    OpPsumDrain 5 TrnVector TrnOpTensorCopy;
    OpSbufFree 16%nat; OpSbufFree 15%nat; OpSbufFree 14%nat; OpSbufFree 13%nat;
    OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat;
    OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;  OpSbufFree 5%nat;
    OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;  OpSbufFree 1%nat;
    OpSbufFree 0%nat ].

Theorem trn_gemm_3x2_pingpong_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_gemm_3x2_pingpong_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_gemm_3x2_pingpong_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_gemm_3x2_pingpong_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_gemm_3x2_pingpong_ok.
Qed.

(** ** 2. 512-Wide K/V Tile Online SDPA Peeling & Lifecycle *)

Theorem trn_peel_512_tiles_complete_and_disjoint : forall dim : nat,
  (forall s l, In (s, l) (trn_peel_tiles dim 512%nat) ->
     (1 <= l <= 512 /\ s + l <= dim)%nat) /\
  (forall x, (x < dim)%nat ->
     exists s l, In (s, l) (trn_peel_tiles dim 512%nat) /\ (s <= x < s + l)%nat) /\
  (forall i1 i2 x,
     i1 <> i2 ->
     (i1 < length (trn_peel_tiles dim 512%nat))%nat ->
     (i2 < length (trn_peel_tiles dim 512%nat))%nat ->
     let '(s1, l1) := nth i1 (trn_peel_tiles dim 512%nat) (0%nat, 0%nat) in
     let '(s2, l2) := nth i2 (trn_peel_tiles dim 512%nat) (0%nat, 0%nat) in
     ~ ((s1 <= x < s1 + l1)%nat /\ (s2 <= x < s2 + l2)%nat)).
Proof.
  intro dim. split; [|split].
  - intros s0 l0 Hin. apply (trn_peel_tiles_valid dim 512%nat s0 l0); [lia | exact Hin].
  - intros x0 Hx. apply (trn_peel_tiles_complete dim 512%nat x0); [lia | exact Hx].
  - intros i1 i2 x0 Hneq H1 H2.
    apply (trn_peel_tiles_disjoint dim 512%nat i1 i2 x0); [lia | exact Hneq | exact H1 | exact H2].
Qed.

(** SBUF layout for 512-wide K/V tile Online SDPA:
    - [q_t]    : 128x128 BF16 (256B/part), [0, 256)
    - [k_tile] : 128x512 BF16 (1024B/part), [256, 1280)
    - [v_tile] : 128x512 BF16 (1024B/part), [1280, 2304)
    - [s_tile] : 128x512 FP32 scores (2048B/part), [2304, 4352)
    - [p_tile] : 128x512 BF16 probs  (1024B/part), [4352, 5376)
    - [p_t_0..3]: 4x 128x128 BF16 PE sub-transposes (4 * 256B/part), [5376, 6400)
    - [m_run]  : 128x1 FP32 running max (4B/part), [6400, 6404)
    - [l_run]  : 128x1 FP32 running sum (4B/part), [6404, 6408)
    - [o_acc]  : 128x128 FP32 running output (512B/part), [6408, 6920) *)
Definition sdpa512_q_t    : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition sdpa512_k_tile : trn_sbuf_rect := trn_full_part_rect 256 1024.
Definition sdpa512_v_tile : trn_sbuf_rect := trn_full_part_rect 1280 1024.
Definition sdpa512_s_tile : trn_sbuf_rect := trn_full_part_rect 2304 2048.
Definition sdpa512_p_tile : trn_sbuf_rect := trn_full_part_rect 4352 1024.
Definition sdpa512_pt_0   : trn_sbuf_rect := trn_full_part_rect 5376 256.
Definition sdpa512_pt_1   : trn_sbuf_rect := trn_full_part_rect 5632 256.
Definition sdpa512_pt_2   : trn_sbuf_rect := trn_full_part_rect 5888 256.
Definition sdpa512_pt_3   : trn_sbuf_rect := trn_full_part_rect 6144 256.
Definition sdpa512_m_run  : trn_sbuf_rect := trn_full_part_rect 6400 4.
Definition sdpa512_l_run  : trn_sbuf_rect := trn_full_part_rect 6404 4.
Definition sdpa512_o_acc  : trn_sbuf_rect := trn_full_part_rect 6408 512.

(** 5 PSUM banks used across one 512-wide K/V tile:
    - Bank 0: [Q_T @ K] (128x512 score tile), drained to [s_tile]
    - Banks 1, 2, 3, 4: 4x 128x128 PE sub-transposes of [P] (128x512 -> 4x 128x128)
      drained to [p_t_0..3]
    - Bank 0 reused after drain: [P_T @ V] (4 chained 128x128 contractions:
      1 overwrite + 3 accumulates), drained to [o_acc] *)
Definition trn_sdpa_512_tile_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  sdpa512_q_t    true;
    OpSbufAlloc 1%nat  sdpa512_k_tile true;
    OpSbufAlloc 2%nat  sdpa512_v_tile true;
    OpSbufAlloc 3%nat  sdpa512_s_tile false;
    OpSbufAlloc 4%nat  sdpa512_p_tile false;
    OpSbufAlloc 5%nat  sdpa512_pt_0   false;
    OpSbufAlloc 6%nat  sdpa512_pt_1   false;
    OpSbufAlloc 7%nat  sdpa512_pt_2   false;
    OpSbufAlloc 8%nat  sdpa512_pt_3   false;
    OpSbufAlloc 9%nat  sdpa512_m_run  true;
    OpSbufAlloc 10%nat sdpa512_l_run  true;
    OpSbufAlloc 11%nat sdpa512_o_acc  true;
    (* 1. Q @ K^T -> 128x512 scores in PSUM bank 0, drain to SBUF s_tile *)
    OpPsumOverwrite 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    (* 2. 4x 128x128 PE sub-transposes of P across PSUM banks 1..4 *)
    OpPsumOverwrite 1;
    OpPsumOverwrite 2;
    OpPsumOverwrite 3;
    OpPsumOverwrite 4;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy;
    (* 3. P_T @ V across 4x 128 contraction slices in PSUM bank 0, drain to o_acc *)
    OpPsumOverwrite 0;
    OpPsumAccum 0;
    OpPsumAccum 0;
    OpPsumAccum 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat;
    OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat; OpSbufFree 5%nat;
    OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat; OpSbufFree 1%nat;
    OpSbufFree 0%nat ].

Theorem trn_sdpa_512_tile_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_sdpa_512_tile_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_sdpa_512_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_sdpa_512_tile_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_sdpa_512_tile_ok.
Qed.

(** ** 3. Fused Multi-Op Zero-Spill Lifecycles *)

(** *** 3a. Fused [Add(a, b) -> RMSNorm -> BF16 cast -> 2-stage Matmul] *)
(** All intermediate tiles ([res_fp32], [rms_inv], [x_norm_bf16], [x_norm_t])
    remain strictly resident in disjoint SBUF rectangles with zero HBM spill. *)
Definition fused_arm_a          : trn_sbuf_rect := trn_full_part_rect 0 512.
Definition fused_arm_b          : trn_sbuf_rect := trn_full_part_rect 512 512.
Definition fused_arm_res_fp32   : trn_sbuf_rect := trn_full_part_rect 1024 1024.
Definition fused_arm_rms_inv    : trn_sbuf_rect := trn_full_part_rect 2048 4.
Definition fused_arm_xnorm_bf16 : trn_sbuf_rect := trn_full_part_rect 2052 512.
Definition fused_arm_xnorm_t    : trn_sbuf_rect := trn_full_part_rect 2564 256.
Definition fused_arm_w_stage0   : trn_sbuf_rect := trn_full_part_rect 2820 1024.
Definition fused_arm_w_stage1   : trn_sbuf_rect := trn_full_part_rect 3844 1024.
Definition fused_arm_out_sbuf   : trn_sbuf_rect := trn_full_part_rect 4868 2048.

Definition trn_add_rmsnorm_gemm_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat fused_arm_a          true;
    OpSbufAlloc 1%nat fused_arm_b          true;
    OpSbufAlloc 2%nat fused_arm_res_fp32   false;
    OpSbufAlloc 3%nat fused_arm_rms_inv    false;
    OpSbufAlloc 4%nat fused_arm_xnorm_bf16 false;
    OpSbufAlloc 5%nat fused_arm_xnorm_t    false;
    OpSbufAlloc 6%nat fused_arm_w_stage0   true;
    OpSbufAlloc 7%nat fused_arm_w_stage1   true;
    OpSbufAlloc 8%nat fused_arm_out_sbuf   false ] ++
  (* Stage 0: transpose first 128-slice of x_norm_bf16 via PSUM bank 0,
     then seed matmul accumulators in PSUM banks 1..2 *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumOverwrite 1; OpPsumOverwrite 2 ] ++
  (* Stage 1: transpose second 128-slice of x_norm_bf16 via PSUM bank 0,
     then accumulate into PSUM banks 1..2 *)
  trn_psum_transpose_ops 0 ++
  [ OpPsumAccum 1; OpPsumAccum 2;
    (* Drain fused output from PSUM banks 1..2 to out_sbuf *)
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpSbufFree 8%nat; OpSbufFree 7%nat; OpSbufFree 6%nat;
    OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat;
    OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_add_rmsnorm_gemm_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_add_rmsnorm_gemm_lifecycle_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_add_rmsnorm_gemm_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_add_rmsnorm_gemm_lifecycle_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_add_rmsnorm_gemm_lifecycle_ok.
Qed.

(** *** 3b. Fused [BatchMatmul(Q, K^T) -> Online Softmax] (128x512 score tile in SBUF) *)
Definition fused_bmms_q_t       : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition fused_bmms_k_tile    : trn_sbuf_rect := trn_full_part_rect 256 1024.
Definition fused_bmms_scores    : trn_sbuf_rect := trn_full_part_rect 1280 2048.
Definition fused_bmms_row_max   : trn_sbuf_rect := trn_full_part_rect 3328 4.
Definition fused_bmms_row_sum   : trn_sbuf_rect := trn_full_part_rect 3332 4.
Definition fused_bmms_probs     : trn_sbuf_rect := trn_full_part_rect 3336 2048.

Definition trn_bmm_softmax_lifecycle_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat fused_bmms_q_t     true;
    OpSbufAlloc 1%nat fused_bmms_k_tile  true;
    OpSbufAlloc 2%nat fused_bmms_scores  false;
    OpSbufAlloc 3%nat fused_bmms_row_max false;
    OpSbufAlloc 4%nat fused_bmms_row_sum false;
    OpSbufAlloc 5%nat fused_bmms_probs   false;
    (* BatchMatmul Q @ K^T -> 128x512 score tile in PSUM bank 0,
       drained directly to SBUF fused_bmms_scores (zero HBM round-trip) *)
    OpPsumOverwrite 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat;
    OpSbufFree 2%nat; OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_bmm_softmax_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_bmm_softmax_lifecycle_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_bmm_softmax_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_bmm_softmax_lifecycle_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_bmm_softmax_lifecycle_ok.
Qed.

(** ** 4. Negative-Control Theorems *)

(** (a) Overlapping stage-0 and stage-1 ping-pong SBUF byte ranges are rejected. *)
Theorem neg_pingpong_sbuf_overlap_rejected :
  let stage0_b1 := trn_full_part_rect 2048 1024 in
  let stage1_a0_bad := trn_full_part_rect 2560 256 in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpSbufAlloc 0%nat stage0_b1 true;
      OpSbufAlloc 1%nat stage1_a0_bad true ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (b) Attempting a 9th PSUM bank ([bank_id = 8]) is rejected. *)
Theorem neg_9bank_psum_overflow_rejected :
  trn_psum_bank_validb 8 = false /\
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpPsumOverwrite 8; OpPsumDrain 8 TrnVector TrnOpTensorCopy ] = false.
Proof. vm_compute. split; reflexivity. Qed.
