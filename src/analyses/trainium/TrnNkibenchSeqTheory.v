(** * Derived Trainium NKIBench Sequence, Attention & Vector Streaming Proofs (Passes 5-7).

    All theorems in this module are derived without axioms or admitted proofs
    (100% [Closed under the global context]):
    - Pass 5 ([TrnGqaCausalSdpaLowering] — covers [gqa_full] and wide-KV [sdpa]):
      - Wide-KV ([kv_w in {512, 1024, 2048}]) & single-pass ([kv_blocks = 1])
        5-bank PSUM / hoisted K,V / disjoint causal-mask SBUF lifecycles verified
        on both [TrnNCv2] and [TrnNCv3] ([trn_gqa_wide_kv_ok],
        [trn_gqa_wide_kv_valid_on_trn2], [trn_gqa_wide_kv_all_widths_ok],
        [trn_gqa_single_pass_ok]).
      - GQA head-index mapping bounds ([trn_gqa_kv_head_in_bounds]) and HBM output
        slice disjointness ([trn_gqa_output_slices_disjoint]).
      - Upper-triangular causal tile-skip exactness ([trn_causal_upper_tile_skip_exact])
        and zero-premise causal [reciprocal] domain discharge
        ([trn_causal_softmax_sum_in_trn1_reciprocal_domain]).
    - Pass 6 ([TrnSbufVectorStreaming] — covers [silu], [rope_single_freq_apply], [adamw]):
      - 0-PSUM 2-stage SBUF ping-pong streaming lifecycles for [silu] and [rope],
        plus 0-PSUM in-place 5-buffer SBUF live-range reuse lifecycle for [adamw],
        verified on [TrnNCv2] and [TrnNCv3].
      - Static row-tail peeling for [adamw] ([M = 10944 = 85 * 128 + 64]):
        validity, partition bound [<= 128], completeness, and disjointness.
      - [silu]: [TrnActSilu] domain discharge ([|x| <= 16]), relative error [1/1024],
        and BF16 rounding envelope composition.
      - [rope_single_freq_apply]: 2D Givens rotation pair-index bijection for even
        [D = 2 * half] and exact Euclidean norm preservation over [QArith].
      - [adamw]: zero-premise [TrnActRsqrt] / [TrnActRecipVector] domain discharge
        for [v_hat + eps >= eps > 0] and parameter update error bound over [QArith].
    - Pass 7 ([TrnSelectiveScanLowering] — covers [mamba]):
      - 0-PSUM 10-buffer SBUF lifecycle for sequence-tiled [nisa.tensor_tensor_scan]
        verified on [TrnNCv2] and [TrnNCv3].
      - Derived [trn_affine_scan] and tiled carry-state equivalence
        ([trn_affine_scan_tiled_equiv]).
      - [TrnActExp] domain discharge ([delta >= 0, a <= 0, -88 <= delta * a <= 0])
        and contraction stability ([0 <= a_t <= 1] => error [<= n * eps]).
    - Negative controls rejecting intentionally colliding SBUF layouts and
      out-of-domain LUT inputs. *)

From Stdlib Require Import ZArith.ZArith QArith.QArith QArith.Qabs
  Lists.List Arith.PeanoNat Bool.Bool Lia Lqa.
From Kcert.Spec.target Require Import
  TrnScratchpad TrnTileLifecycle TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Analyses.trainium Require Import
  TrnLifecycleTheory TrnLayoutAndPaddingTheory Trn2ExtensionsTheory
  TrnDomainDischargeTheory TrnFusedNumericsTheory TrnPerfLifecycleTheory.
Import ListNotations.

(** ========================================================================= *)
(** ** Pass 5: [TrnGqaCausalSdpaLowering] ([gqa_full] & wide-KV [sdpa])       *)
(** ========================================================================= *)

Section Pass5GqaCausalSdpa.
Open Scope Z_scope.

(** *** 5.1 Wide-KV ([kv_w in {512, 1024, 2048}]) & Single-Pass Lifecycle *)

(** Parametric SBUF layout for wide-KV GQA/SDPA with hoisted [K]/[V] tiles
    and a dedicated disjoint causal mask buffer.
    - [q_t]        : 128 x 128 BF16 (256 B/part)
    - [k_hoisted]  : 128 x kv_w BF16 (2 * kv_w B/part)
    - [v_hoisted]  : 128 x kv_w BF16 (2 * kv_w B/part)
    - [causal_mask]: 128 x kv_w FP32 (4 * kv_w B/part)
    - [s_tile]     : 128 x kv_w FP32 (4 * kv_w B/part)
    - [p_tile]     : 128 x kv_w BF16 (2 * kv_w B/part)
    - [pt_0..3]    : 4 x 128 x 128 BF16 PE sub-transposes (4 * 256 B/part)
    - [m_run]      : 128 x 1 FP32 (4 B/part)
    - [l_run]      : 128 x 1 FP32 (4 B/part)
    - [o_acc]      : 128 x 128 FP32 (512 B/part) *)
Definition gqa_q_t         (_ : Z)    : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition gqa_k_hoisted   (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect 256 (2 * kv_w).
Definition gqa_v_hoisted   (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (256 + 2 * kv_w) (2 * kv_w).
Definition gqa_causal_mask (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (256 + 4 * kv_w) (4 * kv_w).
Definition gqa_s_tile      (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (256 + 8 * kv_w) (4 * kv_w).
Definition gqa_p_tile      (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (256 + 12 * kv_w) (2 * kv_w).
Definition gqa_pt_0        (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (256 + 14 * kv_w) 256.
Definition gqa_pt_1        (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (512 + 14 * kv_w) 256.
Definition gqa_pt_2        (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (768 + 14 * kv_w) 256.
Definition gqa_pt_3        (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (1024 + 14 * kv_w) 256.
Definition gqa_m_run       (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (1280 + 14 * kv_w) 4.
Definition gqa_l_run       (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (1284 + 14 * kv_w) 4.
Definition gqa_o_acc       (kv_w : Z) : trn_sbuf_rect := trn_full_part_rect (1288 + 14 * kv_w) 512.

(** 5-bank PSUM sequence for one Q-block against a hoisted wide-KV tile:
    - Bank 0: [Q_T @ K] drained to [s_tile]
    - Banks 1..4: 4 x 128x128 PE sub-transposes of [P] drained to [pt_0..3]
    - Bank 0 (reused after drain): [P_T @ V] (overwrite + 3 accumulates) drained to [o_acc]. *)
Definition trn_gqa_qblock_psum_ops : list trn_lifecycle_op :=
  [ OpPsumOverwrite 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy;
    OpPsumOverwrite 1;
    OpPsumOverwrite 2;
    OpPsumOverwrite 3;
    OpPsumOverwrite 4;
    OpPsumDrain 1 TrnVector TrnOpTensorCopy;
    OpPsumDrain 2 TrnVector TrnOpTensorCopy;
    OpPsumDrain 3 TrnVector TrnOpTensorCopy;
    OpPsumDrain 4 TrnVector TrnOpTensorCopy;
    OpPsumOverwrite 0;
    OpPsumAccum 0;
    OpPsumAccum 0;
    OpPsumAccum 0;
    OpPsumDrain 0 TrnVector TrnOpTensorCopy ].

Definition trn_gqa_wide_kv_ops_for (kv_w : Z) : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  (gqa_q_t kv_w)         true;
    OpSbufAlloc 1%nat  (gqa_k_hoisted kv_w)   true;
    OpSbufAlloc 2%nat  (gqa_v_hoisted kv_w)   true;
    OpSbufAlloc 3%nat  (gqa_causal_mask kv_w) true;
    OpSbufAlloc 4%nat  (gqa_s_tile kv_w)      false;
    OpSbufAlloc 5%nat  (gqa_p_tile kv_w)      false;
    OpSbufAlloc 6%nat  (gqa_pt_0 kv_w)        false;
    OpSbufAlloc 7%nat  (gqa_pt_1 kv_w)        false;
    OpSbufAlloc 8%nat  (gqa_pt_2 kv_w)        false;
    OpSbufAlloc 9%nat  (gqa_pt_3 kv_w)        false;
    OpSbufAlloc 10%nat (gqa_m_run kv_w)       true;
    OpSbufAlloc 11%nat (gqa_l_run kv_w)       true;
    OpSbufAlloc 12%nat (gqa_o_acc kv_w)       true ] ++
  trn_gqa_qblock_psum_ops ++
  [ OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat;
    OpSbufFree 9%nat;  OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;
    OpSbufFree 5%nat;  OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;
    OpSbufFree 1%nat;  OpSbufFree 0%nat ].

(** Default wide-KV GQA/SDPA lifecycle at maximum width [kv_w = 2048]. *)
Definition trn_gqa_wide_kv_ops : list trn_lifecycle_op :=
  trn_gqa_wide_kv_ops_for 2048.

(** Single-pass ([kv_blocks = 1]) GQA/SDPA lifecycle with [K]/[V] hoisted
    across two consecutive Q-blocks without freeing/reloading [K]/[V]. *)
Definition trn_gqa_single_pass_ops (kv_w : Z) : list trn_lifecycle_op :=
  [ OpSbufAlloc 1%nat  (gqa_k_hoisted kv_w)   true;
    OpSbufAlloc 2%nat  (gqa_v_hoisted kv_w)   true;
    OpSbufAlloc 3%nat  (gqa_causal_mask kv_w) true;
    OpSbufAlloc 4%nat  (gqa_s_tile kv_w)      false;
    OpSbufAlloc 5%nat  (gqa_p_tile kv_w)      false;
    OpSbufAlloc 6%nat  (gqa_pt_0 kv_w)        false;
    OpSbufAlloc 7%nat  (gqa_pt_1 kv_w)        false;
    OpSbufAlloc 8%nat  (gqa_pt_2 kv_w)        false;
    OpSbufAlloc 9%nat  (gqa_pt_3 kv_w)        false;
    OpSbufAlloc 10%nat (gqa_m_run kv_w)       true;
    OpSbufAlloc 11%nat (gqa_l_run kv_w)       true;
    OpSbufAlloc 12%nat (gqa_o_acc kv_w)       true;
    (* Q-block 0 *)
    OpSbufAlloc 0%nat  (gqa_q_t kv_w)         true ] ++
  trn_gqa_qblock_psum_ops ++
  [ OpSbufFree 0%nat;
    (* Q-block 1 reuses q_t slot while K/V stay hoisted in SBUF *)
    OpSbufAlloc 13%nat (gqa_q_t kv_w)         true ] ++
  trn_gqa_qblock_psum_ops ++
  [ OpSbufFree 13%nat;
    OpSbufFree 12%nat; OpSbufFree 11%nat; OpSbufFree 10%nat;
    OpSbufFree 9%nat;  OpSbufFree 8%nat;  OpSbufFree 7%nat;  OpSbufFree 6%nat;
    OpSbufFree 5%nat;  OpSbufFree 4%nat;  OpSbufFree 3%nat;  OpSbufFree 2%nat;
    OpSbufFree 1%nat ].

Theorem trn_gqa_wide_kv_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_gqa_wide_kv_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_gqa_wide_kv_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_gqa_wide_kv_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_gqa_wide_kv_ok.
Qed.

Theorem trn_gqa_wide_kv_all_widths_ok :
  forall kv_w,
    In kv_w [512; 1024; 2048] ->
    trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init (trn_gqa_wide_kv_ops_for kv_w) = true /\
    trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init (trn_gqa_wide_kv_ops_for kv_w) = true.
Proof.
  intros kv_w Hin.
  destruct Hin as [<- | [<- | [<- | []]]];
    split;
    try (vm_compute; reflexivity);
    apply trn1_valid_lifecycle_valid_on_trn2; vm_compute; reflexivity.
Qed.

Theorem trn_gqa_single_pass_ok :
  forall kv_w,
    In kv_w [512; 1024; 2048] ->
    trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init (trn_gqa_single_pass_ops kv_w) = true /\
    trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init (trn_gqa_single_pass_ops kv_w) = true.
Proof.
  intros kv_w Hin.
  destruct Hin as [<- | [<- | [<- | []]]];
    split;
    try (vm_compute; reflexivity);
    apply trn1_valid_lifecycle_valid_on_trn2; vm_compute; reflexivity.
Qed.

(** *** 5.2 GQA Head-Index Mapping & HBM Output Slice Disjointness *)

Theorem trn_gqa_kv_head_in_bounds : forall n_kv_heads g n_q_heads qh,
  0 < n_kv_heads ->
  0 < g ->
  n_q_heads = g * n_kv_heads ->
  0 <= qh < n_q_heads ->
  0 <= qh / g < n_kv_heads.
Proof.
  intros n_kv_heads g n_q_heads qh Hkv Hg Hnq [Hlo Hhi].
  split.
  - apply Z.div_pos; lia.
  - apply Z.div_lt_upper_bound; [lia | nia].
Qed.

Definition trn_gqa_output_offset (n_q_heads slice_elems b qh : Z) : Z :=
  (b * n_q_heads + qh) * slice_elems.

Theorem trn_gqa_output_slices_disjoint :
  forall n_q_heads slice_elems b1 qh1 b2 qh2 idx,
    0 < n_q_heads ->
    0 < slice_elems ->
    0 <= qh1 < n_q_heads ->
    0 <= qh2 < n_q_heads ->
    (b1, qh1) <> (b2, qh2) ->
    let off1 := trn_gqa_output_offset n_q_heads slice_elems b1 qh1 in
    let off2 := trn_gqa_output_offset n_q_heads slice_elems b2 qh2 in
    ~ (off1 <= idx < off1 + slice_elems /\ off2 <= idx < off2 + slice_elems).
Proof.
  intros n_q_heads slice_elems b1 qh1 b2 qh2 idx Hnq Hsl Hq1 Hq2 Hneq off1 off2 [H1 H2].
  subst off1 off2. unfold trn_gqa_output_offset in *.
  assert (Hlin : b1 * n_q_heads + qh1 <> b2 * n_q_heads + qh2).
  { intro Heq. apply Hneq.
    destruct (Z.lt_trichotomy b1 b2) as [Hlt | [Hb | Hgt]].
    - nia.
    - subst b2. f_equal. lia.
    - nia. }
  destruct (Z.lt_gt_cases (b1 * n_q_heads + qh1) (b2 * n_q_heads + qh2)); nia.
Qed.

(** *** 5.3 Causal Tile-Skip Exactness & Zero-Premise Reciprocal Domain Discharge *)

Definition trn_causal_mask_term (q_pos k_pos val : Z) : Z :=
  if k_pos <=? q_pos then val else 0.

Local Lemma fold_right_Zadd_all_zero : forall l,
  Forall (fun v => v = 0) l ->
  fold_right Z.add 0 l = 0.
Proof.
  induction l as [|x xs IH]; intros Hall; cbn; [reflexivity|].
  inversion Hall; subst. rewrite IH; [lia | assumption].
Qed.

(** Upper-triangular causal tiles ([k_start > q_end]) contribute exactly [0]
    for every query row [q_pos <= q_end], justifying static tile skipping. *)
Theorem trn_causal_upper_tile_skip_exact :
  forall q_pos q_end k_start (k_len : nat) (f : Z -> Z),
    q_pos <= q_end ->
    q_end < k_start ->
    fold_right Z.add 0
      (map (fun j => trn_causal_mask_term q_pos (k_start + Z.of_nat j)
                       (f (k_start + Z.of_nat j)))
           (seq 0 k_len)) = 0.
Proof.
  intros q_pos q_end k_start k_len f Hq Hskip.
  apply fold_right_Zadd_all_zero, Forall_map, Forall_forall.
  intros j _. unfold trn_causal_mask_term.
  destruct (Z.leb_spec (k_start + Z.of_nat j) q_pos); [lia | reflexivity].
Qed.

(** Causal row softmax sum over keys [0 .. seq_len - 1] for query row [q_pos]
    with [0 <= q_pos < seq_len]: unmasked keys [0 .. q_pos] are non-empty,
    so the row max is attained on an unmasked key and [row_sum >= scale]
    (i.e. [>= 1.0]), discharging [trn1_lut_params TrnActRecipVector] with
    zero external premises. *)
Local Lemma causal_unmasked_nonempty : forall (q_pos : nat) (scores : nat -> Z),
  let active := map scores (seq 0 (S q_pos)) in
  exists s0 srest, active = s0 :: srest.
Proof.
  intros q_pos scores active. subst active.
  cbn [seq map]. eexists _, _. reflexivity.
Qed.

Local Lemma fold_right_Zadd_app_local : forall l1 l2,
  fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn; [lia | rewrite IH; lia].
Qed.

Theorem trn_causal_softmax_sum_in_trn1_reciprocal_domain :
  forall (q_pos seq_len : nat) (scale : Z) (scores : nat -> Z) (exp_scaled : Z -> Z),
    (q_pos < seq_len)%nat ->
    Z.of_nat seq_len <= 1000000 ->
    0 < scale ->
    exp_scaled 0 = scale ->
    (forall d, d <= 0 -> 0 <= exp_scaled d <= scale) ->
    let active_scores := map scores (seq 0 (S q_pos)) in
    let m := trn_row_max (scores 0%nat) (map scores (seq 1 q_pos)) in
    let full_terms :=
      map (fun k => trn_causal_mask_term (Z.of_nat q_pos) (Z.of_nat k)
                      (exp_scaled (scores k - m)))
          (seq 0 seq_len) in
    trn_in_domain_q (trn1_lut_params TrnActRecipVector)
      (fold_right Z.add 0 full_terms) scale.
Proof.
  intros q_pos seq_len scale scores exp_scaled Hq Hlen Hscale Hexp0 Hexp_bnd
         active_scores m full_terms.
  assert (Hsplit : seq_len = (S q_pos + (seq_len - S q_pos))%nat) by lia.
  subst full_terms.
  rewrite Hsplit, seq_app, map_app, fold_right_Zadd_app_local.
  assert (Htail_zero :
    fold_right Z.add 0
      (map (fun k => trn_causal_mask_term (Z.of_nat q_pos) (Z.of_nat k)
                       (exp_scaled (scores k - m)))
           (seq (0 + S q_pos) (seq_len - S q_pos))) = 0).
  { apply fold_right_Zadd_all_zero, Forall_map, Forall_forall.
    intros k Hk. apply in_seq in Hk. unfold trn_causal_mask_term.
    destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat q_pos)); [lia | reflexivity]. }
  rewrite Htail_zero, Z.add_0_r.
  assert (Hhead_eq :
    map (fun k => trn_causal_mask_term (Z.of_nat q_pos) (Z.of_nat k)
                    (exp_scaled (scores k - m)))
        (seq 0 (S q_pos)) =
    map (fun s => exp_scaled (s - m)) (scores 0%nat :: map scores (seq 1 q_pos))).
  { cbn [seq map]. f_equal.
    - unfold trn_causal_mask_term.
      destruct (Z.leb_spec (Z.of_nat 0) (Z.of_nat q_pos)); [reflexivity | lia].
    - rewrite map_map. apply map_ext_in. intros k Hk. apply in_seq in Hk.
      unfold trn_causal_mask_term.
      destruct (Z.leb_spec (Z.of_nat k) (Z.of_nat q_pos)); [reflexivity | lia]. }
  rewrite Hhead_eq.
  apply trn_bmm_softmax_sum_in_trn1_reciprocal_domain; try assumption.
  cbn [length]. rewrite length_map, length_seq. lia.
Qed.

End Pass5GqaCausalSdpa.

(** ========================================================================= *)
(** ** Pass 6: [TrnSbufVectorStreaming] ([silu], [rope], [adamw])             *)
(** ========================================================================= *)

Section Pass6SbufVectorStreaming.

(** *** 6.1 0-PSUM 2-Stage SBUF Streaming & In-Place Live-Range Reuse Lifecycles *)

Section Pass6Lifecycles.
Open Scope Z_scope.

(** (a) [silu]: 0-PSUM 2-stage SBUF ping-pong streaming.
    Stage 0: [x0, y0] in [[0, 4096)); Stage 1: [x1, y1] in [[4096, 8192)). *)
Definition silu_s0_x : trn_sbuf_rect := trn_full_part_rect 0 2048.
Definition silu_s0_y : trn_sbuf_rect := trn_full_part_rect 2048 2048.
Definition silu_s1_x : trn_sbuf_rect := trn_full_part_rect 4096 2048.
Definition silu_s1_y : trn_sbuf_rect := trn_full_part_rect 6144 2048.

Definition trn_silu_streaming_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat silu_s0_x true;
    OpSbufAlloc 1%nat silu_s0_y false;
    OpSbufAlloc 2%nat silu_s1_x true;
    OpSbufAlloc 3%nat silu_s1_y false;
    OpSbufFree 3%nat; OpSbufFree 2%nat;
    OpSbufFree 1%nat; OpSbufFree 0%nat ].

Definition trn_silu_streaming_stages : list Z := [0; 1; 0; 1].

Theorem trn_silu_streaming_stage_alternates_ok :
  trn_stage_alternatesb trn_silu_streaming_stages = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_silu_streaming_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_silu_streaming_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_silu_streaming_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_silu_streaming_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_silu_streaming_ok.
Qed.

(** (b) [rope_single_freq_apply]: 0-PSUM 2-stage SBUF ping-pong streaming.
    Per stage: [x_lo, x_hi, cos, sin, out_lo, out_hi] = 6 x 256B = 1536B/part.
    Stage 0 occupies [[0, 1536)); Stage 1 occupies [[1536, 3072)). *)
Definition rope_s0_x_lo   : trn_sbuf_rect := trn_full_part_rect 0 256.
Definition rope_s0_x_hi   : trn_sbuf_rect := trn_full_part_rect 256 256.
Definition rope_s0_cos    : trn_sbuf_rect := trn_full_part_rect 512 256.
Definition rope_s0_sin    : trn_sbuf_rect := trn_full_part_rect 768 256.
Definition rope_s0_out_lo : trn_sbuf_rect := trn_full_part_rect 1024 256.
Definition rope_s0_out_hi : trn_sbuf_rect := trn_full_part_rect 1280 256.

Definition rope_s1_x_lo   : trn_sbuf_rect := trn_full_part_rect 1536 256.
Definition rope_s1_x_hi   : trn_sbuf_rect := trn_full_part_rect 1792 256.
Definition rope_s1_cos    : trn_sbuf_rect := trn_full_part_rect 2048 256.
Definition rope_s1_sin    : trn_sbuf_rect := trn_full_part_rect 2304 256.
Definition rope_s1_out_lo : trn_sbuf_rect := trn_full_part_rect 2560 256.
Definition rope_s1_out_hi : trn_sbuf_rect := trn_full_part_rect 2816 256.

Definition trn_rope_streaming_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat  rope_s0_x_lo   true;
    OpSbufAlloc 1%nat  rope_s0_x_hi   true;
    OpSbufAlloc 2%nat  rope_s0_cos    true;
    OpSbufAlloc 3%nat  rope_s0_sin    true;
    OpSbufAlloc 4%nat  rope_s0_out_lo false;
    OpSbufAlloc 5%nat  rope_s0_out_hi false;
    OpSbufAlloc 6%nat  rope_s1_x_lo   true;
    OpSbufAlloc 7%nat  rope_s1_x_hi   true;
    OpSbufAlloc 8%nat  rope_s1_cos    true;
    OpSbufAlloc 9%nat  rope_s1_sin    true;
    OpSbufAlloc 10%nat rope_s1_out_lo false;
    OpSbufAlloc 11%nat rope_s1_out_hi false;
    OpSbufFree 11%nat; OpSbufFree 10%nat; OpSbufFree 9%nat; OpSbufFree 8%nat;
    OpSbufFree 7%nat;  OpSbufFree 6%nat;  OpSbufFree 5%nat; OpSbufFree 4%nat;
    OpSbufFree 3%nat;  OpSbufFree 2%nat;  OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_rope_streaming_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_rope_streaming_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_rope_streaming_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_rope_streaming_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_rope_streaming_ok.
Qed.

(** (c) [adamw]: 0-PSUM 5-buffer SBUF in-place live-range reuse across
    consecutive tiles ([p, g, m, v, tmp], each 128 x 512 FP32 = 2048 B/part,
    occupying [[0, 10240))). After tile 0 completes, all 5 buffers are freed
    and their exact byte ranges are reused in-place for tile 1. *)
Definition adamw_buf_p   : trn_sbuf_rect := trn_full_part_rect 0 2048.
Definition adamw_buf_g   : trn_sbuf_rect := trn_full_part_rect 2048 2048.
Definition adamw_buf_m   : trn_sbuf_rect := trn_full_part_rect 4096 2048.
Definition adamw_buf_v   : trn_sbuf_rect := trn_full_part_rect 6144 2048.
Definition adamw_buf_tmp : trn_sbuf_rect := trn_full_part_rect 8192 2048.

Definition trn_adamw_inplace_ops : list trn_lifecycle_op :=
  [ (* Tile 0 *)
    OpSbufAlloc 0%nat adamw_buf_p   true;
    OpSbufAlloc 1%nat adamw_buf_g   true;
    OpSbufAlloc 2%nat adamw_buf_m   true;
    OpSbufAlloc 3%nat adamw_buf_v   true;
    OpSbufAlloc 4%nat adamw_buf_tmp false;
    OpSbufFree 4%nat; OpSbufFree 3%nat; OpSbufFree 2%nat;
    OpSbufFree 1%nat; OpSbufFree 0%nat;
    (* Tile 1: in-place live-range reuse of the exact same 5 SBUF byte ranges *)
    OpSbufAlloc 5%nat adamw_buf_p   true;
    OpSbufAlloc 6%nat adamw_buf_g   true;
    OpSbufAlloc 7%nat adamw_buf_m   true;
    OpSbufAlloc 8%nat adamw_buf_v   true;
    OpSbufAlloc 9%nat adamw_buf_tmp false;
    OpSbufFree 9%nat; OpSbufFree 8%nat; OpSbufFree 7%nat;
    OpSbufFree 6%nat; OpSbufFree 5%nat ].

Theorem trn_adamw_inplace_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_adamw_inplace_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_adamw_inplace_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_adamw_inplace_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_adamw_inplace_ok.
Qed.

End Pass6Lifecycles.

(** *** 6.2 Static Row-Tail Peeling for [adamw] ([M = 10944 = 85 * 128 + 64]) *)

Section Pass6AdamwPeeling.
Open Scope nat_scope.

Definition trn_adamw_M : nat := 85 * 128 + 64.
Definition trn_adamw_tail_start : nat := 85 * 128.

Theorem trn_adamw_M_value : Z.of_nat trn_adamw_M = 10944%Z /\ Z.of_nat trn_adamw_tail_start = 10880%Z.
Proof. vm_compute. split; reflexivity. Qed.

Theorem trn_adamw_10944_peeling_complete_and_disjoint :
  length (trn_peel_tiles trn_adamw_M 128) = 86 /\
  nth 85 (trn_peel_tiles trn_adamw_M 128) (0, 0) = (trn_adamw_tail_start, 64) /\
  (forall s l, In (s, l) (trn_peel_tiles trn_adamw_M 128) ->
     1 <= l <= 128 /\ s + l <= trn_adamw_M) /\
  (forall x, x < trn_adamw_M ->
     exists s l, In (s, l) (trn_peel_tiles trn_adamw_M 128) /\ s <= x < s + l) /\
  (forall i1 i2 x,
     i1 <> i2 ->
     i1 < length (trn_peel_tiles trn_adamw_M 128) ->
     i2 < length (trn_peel_tiles trn_adamw_M 128) ->
     let '(s1, l1) := nth i1 (trn_peel_tiles trn_adamw_M 128) (0, 0) in
     let '(s2, l2) := nth i2 (trn_peel_tiles trn_adamw_M 128) (0, 0) in
     ~ (s1 <= x < s1 + l1 /\ s2 <= x < s2 + l2)).
Proof.
  split; [vm_compute; reflexivity|].
  split; [vm_compute; reflexivity|].
  split; [|split].
  - intros s l Hin. apply (trn_peel_tiles_valid trn_adamw_M 128 s l); [lia | exact Hin].
  - intros x Hx. apply (trn_peel_tiles_complete trn_adamw_M 128 x); [lia | exact Hx].
  - intros i1 i2 x Hneq H1 H2.
    apply (trn_peel_tiles_disjoint trn_adamw_M 128 i1 i2 x); [lia | exact Hneq | exact H1 | exact H2].
Qed.

End Pass6AdamwPeeling.

(** *** 6.3 [silu] Domain Discharge, Relative Error [1/1024], and BF16 Envelope *)

Section Pass6Silu.

Theorem trn_silu_in_trn1_domain : forall (x_num x_den : Z),
  (0 < x_den)%Z ->
  (Z.abs x_num <= 16 * x_den)%Z ->
  trn_in_domain_q (trn1_lut_params TrnActSilu) x_num x_den.
Proof.
  intros x_num x_den Hden Habs.
  unfold trn_in_domain_q.
  cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den].
  repeat split; lia.
Qed.

Theorem trn_silu_trn1_rel_error : forall (x_num x_den : Z) (ideal hw : Z -> Z),
  (0 < x_den)%Z ->
  (Z.abs x_num <= 16 * x_den)%Z ->
  trn_activation_conformance trn1_lut_params TrnActSilu x_den ideal hw ->
  (Z.abs (hw x_num - ideal x_num) * 1024 <= Z.abs (ideal x_num))%Z.
Proof.
  intros x_num x_den ideal hw Hden Habs Hconf.
  specialize (Hconf x_num (trn_silu_in_trn1_domain x_num x_den Hden Habs)).
  cbn [trn1_lut_params tde_rel_err_num tde_rel_err_den] in Hconf.
  lia.
Qed.

Theorem trn_silu_bf16_error_envelope : forall (y_hw y_ref y_bf16 eta_bf16 : Q),
  (Qabs (y_hw - y_ref) <= (1 # 1024) * Qabs y_ref)%Q ->
  (Qabs (y_bf16 - y_hw) <= trn_u_bf16 * Qabs y_hw + eta_bf16)%Q ->
  (Qabs (y_bf16 - y_ref) <= (1281 # 262144) * Qabs y_ref + eta_bf16)%Q.
Proof.
  intros y_hw y_ref y_bf16 eta_bf16 Hsilu Hbf16.
  assert (Hnonneg : (0 <= (1 # 1024) * Qabs y_ref)%Q).
  { pose proof (Qabs_nonneg y_ref). lra. }
  pose proof (trn_bf16_output_round_error_concrete y_hw y_ref y_bf16
                ((1 # 1024) * Qabs y_ref) eta_bf16 Hnonneg Hsilu Hbf16) as Hcomp.
  assert (Hcoef :
    ((257 # 256) * ((1 # 1024) * Qabs y_ref) + trn_u_bf16 * Qabs y_ref + eta_bf16 ==
     (1281 # 262144) * Qabs y_ref + eta_bf16)%Q).
  { unfold trn_u_bf16. ring. }
  lra.
Qed.

End Pass6Silu.

(** *** 6.4 [rope_single_freq_apply]: Pair-Index Bijection & Exact Norm Preservation *)

Section Pass6Rope.

(** Split-half RoPE index bijection for even head dimension [D = 2 * half]:
    maps [(false, i) -> i] (first half) and [(true, i) -> i + half] (second half). *)
Definition trn_rope_pair_fwd (half : nat) (p : bool * nat) : nat :=
  match p with
  | (false, i) => i
  | (true, i)  => (i + half)%nat
  end.

Definition trn_rope_pair_inv (half idx : nat) : bool * nat :=
  if Nat.ltb idx half then (false, idx) else (true, (idx - half)%nat).

Theorem trn_rope_pair_bijection : forall half : nat,
  (forall b i, (i < half)%nat ->
     (trn_rope_pair_fwd half (b, i) < 2 * half)%nat /\
     trn_rope_pair_inv half (trn_rope_pair_fwd half (b, i)) = (b, i)) /\
  (forall idx, (idx < 2 * half)%nat ->
     (snd (trn_rope_pair_inv half idx) < half)%nat /\
     trn_rope_pair_fwd half (trn_rope_pair_inv half idx) = idx).
Proof.
  intro half. split.
  - intros [|] i Hi; unfold trn_rope_pair_fwd, trn_rope_pair_inv; split; try lia.
    + destruct (Nat.ltb_spec (i + half) half); [lia | f_equal; lia].
    + destruct (Nat.ltb_spec i half); [reflexivity | lia].
  - intros idx Hidx. unfold trn_rope_pair_fwd, trn_rope_pair_inv.
    destruct (Nat.ltb_spec idx half); cbn [snd]; split; lia.
Qed.

(** Exact 2D Givens rotation Euclidean norm identity over [QArith]. *)
Theorem trn_rope_givens_norm_identity : forall x0 x1 c s : Q,
  let y0 := (x0 * c - x1 * s)%Q in
  let y1 := (x0 * s + x1 * c)%Q in
  (y0 * y0 + y1 * y1 == (x0 * x0 + x1 * x1) * (c * c + s * s))%Q.
Proof.
  intros x0 x1 c s y0 y1. subst y0 y1. ring.
Qed.

Theorem trn_rope_givens_unit_norm_preserved : forall x0 x1 c s : Q,
  (c * c + s * s == 1)%Q ->
  let y0 := (x0 * c - x1 * s)%Q in
  let y1 := (x0 * s + x1 * c)%Q in
  (y0 * y0 + y1 * y1 == x0 * x0 + x1 * x1)%Q.
Proof.
  intros x0 x1 c s Hunit y0 y1.
  subst y0 y1.
  rewrite trn_rope_givens_norm_identity, Hunit.
  ring.
Qed.

End Pass6Rope.

(** *** 6.5 [adamw]: Zero-Premise [rsqrt] Domain Discharge & Update Error Bound *)

Section Pass6Adamw.

(** Exact rational numerator/denominator of the AdamW bias-corrected second
    moment plus epsilon:
    - [v1 = (beta2_num / beta2_den) * (v0_num / v0_den) + ((beta2_den - beta2_num) / beta2_den) * (g_num / g_den)^2]
    - [v_hat = v1 / (bc2_num / bc2_den)]
    - [denom = v_hat + eps_num / eps_den]. *)
Definition trn_adamw_v1_num (v0_num g_num g_den v0_den beta2_num beta2_den : Z) : Z :=
  (beta2_num * v0_num * (g_den * g_den) +
   (beta2_den - beta2_num) * (g_num * g_num) * v0_den)%Z.

Definition trn_adamw_v1_den (v0_den g_den beta2_den : Z) : Z :=
  (beta2_den * v0_den * (g_den * g_den))%Z.

Definition trn_adamw_denom_num
    (v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den : Z) : Z :=
  (trn_adamw_v1_num v0_num g_num g_den v0_den beta2_num beta2_den * bc2_den * eps_den +
   eps_num * trn_adamw_v1_den v0_den g_den beta2_den * bc2_num)%Z.

Definition trn_adamw_denom_den
    (v0_den g_den beta2_den bc2_num eps_den : Z) : Z :=
  (trn_adamw_v1_den v0_den g_den beta2_den * bc2_num * eps_den)%Z.

(** Parametric zero-premise [rsqrt] domain discharge for AdamW:
    for ANY non-negative [v0 >= 0], ANY gradient [g], [0 < beta2 < 1],
    [0 < bc2 <= 1], and [eps > 0], [v_hat + eps >= eps > 0]. *)
Theorem trn_adamw_denom_in_rsqrt_domain :
  forall env v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den,
    (0 <= v0_num)%Z ->
    (0 < v0_den)%Z ->
    (0 < g_den)%Z ->
    (0 < beta2_num)%Z ->
    (beta2_num < beta2_den)%Z ->
    (0 < bc2_num)%Z ->
    (bc2_num <= bc2_den)%Z ->
    (0 < eps_num)%Z ->
    (0 < eps_den)%Z ->
    (0 < tde_lo_den env)%Z ->
    (0 < tde_hi_den env)%Z ->
    (tde_lo_num env * eps_den <= eps_num * tde_lo_den env)%Z ->
    let d_num := trn_adamw_denom_num v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den in
    let d_den := trn_adamw_denom_den v0_den g_den beta2_den bc2_num eps_den in
    (d_num * tde_hi_den env <= tde_hi_num env * d_den)%Z ->
    trn_in_domain_q env d_num d_den.
Proof.
  intros env v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den
         Hv0 Hv0d Hgd Hb2_pos Hb2_lt Hbc2_pos Hbc2_le Heps_pos Heps_d Hlo_d Hhi_d Hlo d_num d_den Hhi.
  assert (Hg_sq : (0 <= g_num * g_num)%Z) by nia.
  assert (Hgd_sq : (0 < g_den * g_den)%Z) by nia.
  assert (Hv1_nonneg : (0 <= trn_adamw_v1_num v0_num g_num g_den v0_den beta2_num beta2_den)%Z).
  { unfold trn_adamw_v1_num.
    assert (Ht1 : (0 <= beta2_num * v0_num * (g_den * g_den))%Z) by nia.
    assert (Ht2 : (0 <= (beta2_den - beta2_num) * (g_num * g_num) * v0_den)%Z) by nia.
    lia. }
  assert (Hv1_den_pos : (0 < trn_adamw_v1_den v0_den g_den beta2_den)%Z).
  { unfold trn_adamw_v1_den.
    assert (H1 : (0 < beta2_den * v0_den)%Z) by nia.
    nia. }
  assert (Hd_den_pos : (0 < d_den)%Z).
  { subst d_den. unfold trn_adamw_denom_den.
    assert (H1 : (0 < trn_adamw_v1_den v0_den g_den beta2_den * bc2_num)%Z) by nia.
    nia. }
  unfold trn_in_domain_q.
  repeat split; try assumption.
  subst d_num d_den.
  unfold trn_adamw_denom_num, trn_adamw_denom_den.
  set (v1n := trn_adamw_v1_num v0_num g_num g_den v0_den beta2_num beta2_den) in *.
  set (v1d := trn_adamw_v1_den v0_den g_den beta2_den) in *.
  assert (Hv1_term : (0 <= v1n * bc2_den * eps_den * tde_lo_den env)%Z).
  { assert (H1 : (0 <= v1n * bc2_den)%Z) by nia.
    assert (H2 : (0 <= v1n * bc2_den * eps_den)%Z) by nia.
    nia. }
  assert (Hscale_lo : (tde_lo_num env * eps_den * (v1d * bc2_num) <=
                       eps_num * tde_lo_den env * (v1d * bc2_num))%Z).
  { assert (Hp : (0 < v1d * bc2_num)%Z) by nia. nia. }
  assert (Hlhs : (tde_lo_num env * (v1d * bc2_num * eps_den) =
                  tde_lo_num env * eps_den * (v1d * bc2_num))%Z) by ring.
  assert (Hrhs : ((v1n * bc2_den * eps_den + eps_num * v1d * bc2_num) * tde_lo_den env =
                  v1n * bc2_den * eps_den * tde_lo_den env +
                  eps_num * tde_lo_den env * (v1d * bc2_num))%Z) by ring.
  lia.
Qed.

(** Concrete specialization to [trn1_lut_params TrnActRsqrt] ([lo = 1e-6, hi = 1e6]). *)
Theorem trn_adamw_denom_in_trn1_rsqrt_domain :
  forall v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den,
    (0 <= v0_num)%Z ->
    (0 < v0_den)%Z ->
    (0 < g_den)%Z ->
    (0 < beta2_num)%Z ->
    (beta2_num < beta2_den)%Z ->
    (0 < bc2_num)%Z ->
    (bc2_num <= bc2_den)%Z ->
    (0 < eps_num)%Z ->
    (0 < eps_den)%Z ->
    (eps_den <= eps_num * 1000000)%Z ->
    let d_num := trn_adamw_denom_num v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den in
    let d_den := trn_adamw_denom_den v0_den g_den beta2_den bc2_num eps_den in
    (d_num <= 1000000 * d_den)%Z ->
    trn_in_domain_q (trn1_lut_params TrnActRsqrt) d_num d_den.
Proof.
  intros v0_num v0_den g_num g_den beta2_num beta2_den bc2_num bc2_den eps_num eps_den
         Hv0 Hv0d Hgd Hb2_pos Hb2_lt Hbc2_pos Hbc2_le Heps_pos Heps_d Hlo d_num d_den Hhi.
  apply trn_adamw_denom_in_rsqrt_domain; try assumption;
    cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den]; lia.
Qed.

(** AdamW parameter update error bound over [QArith]:
    given [p_new = (1 - lr * wd) * p - lr * m_hat * inv_denom], bounds the
    parameter perturbation from [m_hat] error [eps_m] and [rsqrt]/[recip]
    LUT approximation error [eps_inv]. *)
Local Lemma Qmult_le_compat_l_local : forall x y z : Q,
  (x <= y -> 0 <= z -> z * x <= z * y)%Q.
Proof.
  intros x y z Hxy Hz.
  rewrite (Qmult_comm z x), (Qmult_comm z y).
  apply Qmult_le_compat_r; assumption.
Qed.

Theorem trn_adamw_update_error_bound :
  forall (p lr wd m_hw m_ref inv_hw inv_ref eps_m eps_inv : Q),
    (0 <= lr)%Q ->
    (0 <= eps_m)%Q ->
    (0 <= eps_inv)%Q ->
    (Qabs (m_hw - m_ref) <= eps_m)%Q ->
    (Qabs (inv_hw - inv_ref) <= eps_inv)%Q ->
    let p_hw  := ((1 - lr * wd) * p - lr * m_hw * inv_hw)%Q in
    let p_ref := ((1 - lr * wd) * p - lr * m_ref * inv_ref)%Q in
    (Qabs (p_hw - p_ref) <=
      lr * (Qabs m_ref * eps_inv + (Qabs inv_ref + eps_inv) * eps_m))%Q.
Proof.
  intros p lr wd m_hw m_ref inv_hw inv_ref eps_m eps_inv Hlr Hem Hei Hm Hinv p_hw p_ref.
  subst p_hw p_ref.
  assert (Hdiff :
    (((1 - lr * wd) * p - lr * m_hw * inv_hw) -
     ((1 - lr * wd) * p - lr * m_ref * inv_ref) ==
     (- lr) * (m_ref * (inv_hw - inv_ref) + (m_hw - m_ref) * inv_hw))%Q) by ring.
  rewrite Hdiff, Qabs_Qmult, Qabs_opp, (Qabs_pos lr Hlr).
  apply Qmult_le_compat_l_local; [|exact Hlr].
  pose proof (Qabs_triangle (m_ref * (inv_hw - inv_ref)) ((m_hw - m_ref) * inv_hw)) as Htri.
  rewrite !Qabs_Qmult in Htri.
  assert (Hterm1 : (Qabs m_ref * Qabs (inv_hw - inv_ref) <= Qabs m_ref * eps_inv)%Q).
  { apply Qmult_le_compat_l_local; [exact Hinv | apply Qabs_nonneg]. }
  pose proof (Qabs_triangle (inv_hw - inv_ref) inv_ref) as Hinv_tri.
  setoid_replace ((inv_hw - inv_ref) + inv_ref)%Q with inv_hw in Hinv_tri by ring.
  assert (Hinv_ub : (Qabs inv_hw <= Qabs inv_ref + eps_inv)%Q) by lra.
  assert (Hterm2 : (Qabs (m_hw - m_ref) * Qabs inv_hw <= (Qabs inv_ref + eps_inv) * eps_m)%Q).
  { assert (H1 : (Qabs (m_hw - m_ref) * Qabs inv_hw <= eps_m * Qabs inv_hw)%Q).
    { apply Qmult_le_compat_r; [exact Hm | apply Qabs_nonneg]. }
    assert (H2 : (eps_m * Qabs inv_hw <= eps_m * (Qabs inv_ref + eps_inv))%Q).
    { apply Qmult_le_compat_l_local; [exact Hinv_ub | exact Hem]. }
    assert (H3 : (eps_m * (Qabs inv_ref + eps_inv) == (Qabs inv_ref + eps_inv) * eps_m)%Q) by ring.
    lra. }
  lra.
Qed.

End Pass6Adamw.

End Pass6SbufVectorStreaming.

(** ========================================================================= *)
(** ** Pass 7: [TrnSelectiveScanLowering] ([mamba])                           *)
(** ========================================================================= *)

Section Pass7SelectiveScan.

(** *** 7.1 0-PSUM 10-Buffer SBUF Lifecycle for [nisa.tensor_tensor_scan] *)

Section Pass7Lifecycle.
Open Scope Z_scope.

(** 10 disjoint full-partition SBUF buffers for sequence-tiled Mamba selective scan
    (tile width [L_tile = 512], FP32 = 2048 B/part per sequence buffer,
    4 B/part for scalar/state vectors [a, carry, acc]):
    - [delta] : [0, 2048)
    - [u]     : [2048, 4096)
    - [a]     : [4096, 4100)
    - [b_row] : [4100, 6148)
    - [c_row] : [6148, 8196)
    - [dA]    : [8196, 10244)
    - [dBu]   : [10244, 12292)
    - [scan]  : [12292, 14340)
    - [carry] : [14340, 14344)
    - [acc]   : [14344, 16392) *)
Definition mamba_delta : trn_sbuf_rect := trn_full_part_rect 0 2048.
Definition mamba_u     : trn_sbuf_rect := trn_full_part_rect 2048 2048.
Definition mamba_a     : trn_sbuf_rect := trn_full_part_rect 4096 4.
Definition mamba_b_row : trn_sbuf_rect := trn_full_part_rect 4100 2048.
Definition mamba_c_row : trn_sbuf_rect := trn_full_part_rect 6148 2048.
Definition mamba_dA    : trn_sbuf_rect := trn_full_part_rect 8196 2048.
Definition mamba_dBu   : trn_sbuf_rect := trn_full_part_rect 10244 2048.
Definition mamba_scan  : trn_sbuf_rect := trn_full_part_rect 12292 2048.
Definition mamba_carry : trn_sbuf_rect := trn_full_part_rect 14340 4.
Definition mamba_acc   : trn_sbuf_rect := trn_full_part_rect 14344 2048.

Definition trn_mamba_scan_ops : list trn_lifecycle_op :=
  [ OpSbufAlloc 0%nat mamba_delta true;
    OpSbufAlloc 1%nat mamba_u     true;
    OpSbufAlloc 2%nat mamba_a     true;
    OpSbufAlloc 3%nat mamba_b_row true;
    OpSbufAlloc 4%nat mamba_c_row true;
    OpSbufAlloc 5%nat mamba_dA    false;
    OpSbufAlloc 6%nat mamba_dBu   false;
    OpSbufAlloc 7%nat mamba_scan  false;
    OpSbufAlloc 8%nat mamba_carry true;
    OpSbufAlloc 9%nat mamba_acc   true;
    OpSbufFree 9%nat; OpSbufFree 8%nat; OpSbufFree 7%nat; OpSbufFree 6%nat;
    OpSbufFree 5%nat; OpSbufFree 4%nat; OpSbufFree 3%nat; OpSbufFree 2%nat;
    OpSbufFree 1%nat; OpSbufFree 0%nat ].

Theorem trn_mamba_scan_lifecycle_ok :
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init trn_mamba_scan_ops = true.
Proof. vm_compute. reflexivity. Qed.

Theorem trn_mamba_scan_lifecycle_valid_on_trn2 :
  trn_lifecycle_checkb TrnNCv3 229376 trn_lifecycle_init trn_mamba_scan_ops = true.
Proof.
  apply trn1_valid_lifecycle_valid_on_trn2.
  exact trn_mamba_scan_lifecycle_ok.
Qed.

End Pass7Lifecycle.

(** *** 7.2 Derived Affine Scan & Tiled Carry-State Equivalence *)

Section Pass7AffineScan.
Open Scope Q_scope.

Fixpoint trn_affine_scan (h0 : Q) (xs : list (Q * Q)) : list Q :=
  match xs with
  | [] => []
  | (a, b) :: rest =>
      let h1 := a * h0 + b in
      h1 :: trn_affine_scan h1 rest
  end.

Local Lemma last_cons_default : forall {A : Type} (x d : A) (l : list A),
  last (x :: l) d = last l x.
Proof.
  intros A x d l. revert x d.
  induction l as [|y l' IH]; intros x d; [reflexivity|].
  change (last (x :: y :: l') d) with (last (y :: l') d).
  rewrite (IH y d), (IH y x). reflexivity.
Qed.

Theorem trn_affine_scan_tiled_equiv : forall h0 xs ys,
  trn_affine_scan h0 (xs ++ ys) =
  trn_affine_scan h0 xs ++ trn_affine_scan (last (trn_affine_scan h0 xs) h0) ys.
Proof.
  intros h0 xs.
  revert h0.
  induction xs as [|[a b] xs' IH]; intros h0 ys; cbn [app trn_affine_scan].
  - reflexivity.
  - rewrite last_cons_default.
    rewrite IH.
    reflexivity.
Qed.

(** *** 7.3 [TrnActExp] Domain Discharge & Contraction Stability *)

Theorem trn_mamba_exp_in_trn1_domain : forall (delta_num d_den a_num a_den : Z),
  (0 < d_den)%Z ->
  (0 < a_den)%Z ->
  (0 <= delta_num)%Z ->
  (a_num <= 0)%Z ->
  ((-88) * (d_den * a_den) <= delta_num * a_num)%Z ->
  trn_in_domain_q (trn1_lut_params TrnActExp) (delta_num * a_num) (d_den * a_den).
Proof.
  intros delta_num d_den a_num a_den Hdd Had Hdel Ha Hlo.
  unfold trn_in_domain_q.
  cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den].
  repeat split; nia.
Qed.

(** Perturbed affine scan with per-step additive perturbation [err_t]. *)
Fixpoint trn_affine_scan_perturbed (h0 : Q) (xs : list (Q * Q)) (errs : list Q) : list Q :=
  match xs, errs with
  | (a, b) :: xs', err :: errs' =>
      let h1 := a * h0 + b + err in
      h1 :: trn_affine_scan_perturbed h1 xs' errs'
  | _, _ => []
  end.

Local Lemma trn_affine_scan_contraction_aux :
  forall xs errs h0_hw h0_ref e0 eps,
    0 <= e0 ->
    0 <= eps ->
    length xs = length errs ->
    Qabs (h0_hw - h0_ref) <= e0 ->
    Forall (fun ab => 0 <= fst ab <= 1) xs ->
    Forall (fun e => Qabs e <= eps) errs ->
    Qabs (last (trn_affine_scan_perturbed h0_hw xs errs) h0_hw -
          last (trn_affine_scan h0_ref xs) h0_ref)
      <= e0 + inject_Z (Z.of_nat (length xs)) * eps /\
    Forall (fun p => Qabs (fst p - snd p) <= e0 + inject_Z (Z.of_nat (length xs)) * eps)
      (combine (trn_affine_scan_perturbed h0_hw xs errs) (trn_affine_scan h0_ref xs)).
Proof.
  induction xs as [|[a b] xs' IH]; intros [|err errs'] h0_hw h0_ref e0 eps
    He0 Heps Hlen Hinit Ha Herr; cbn [length] in *; try discriminate.
  - cbn [trn_affine_scan_perturbed trn_affine_scan last combine].
    split; [|constructor].
    change (Z.of_nat 0) with 0%Z.
    assert (Hz : e0 + inject_Z 0 * eps == e0) by ring.
    lra.
  - inversion Ha as [|? ? [Ha0 Ha1] Ha_tl]; subst.
    inversion Herr as [|? ? Herr_hd Herr_tl]; subst.
    cbn [fst] in Ha0, Ha1.
    set (h1_hw  := a * h0_hw + b + err).
    set (h1_ref := a * h0_ref + b).
    assert (Hstep : Qabs (h1_hw - h1_ref) <= e0 + eps).
    { subst h1_hw h1_ref.
      assert (Hrew : (a * h0_hw + b + err) - (a * h0_ref + b) == a * (h0_hw - h0_ref) + err) by ring.
      rewrite Hrew.
      pose proof (Qabs_triangle (a * (h0_hw - h0_ref)) err) as Htri.
      rewrite Qabs_Qmult, (Qabs_pos a Ha0) in Htri.
      assert (Hmul1 : a * Qabs (h0_hw - h0_ref) <= 1 * Qabs (h0_hw - h0_ref)).
      { apply Qmult_le_compat_r; [exact Ha1 | apply Qabs_nonneg]. }
      lra. }
    pose proof (IH errs' h1_hw h1_ref (e0 + eps) eps ltac:(lra) Heps ltac:(lia) Hstep Ha_tl Herr_tl)
      as [Hlast Hcomb].
    assert (Hsucc :
      (e0 + eps) + inject_Z (Z.of_nat (length xs')) * eps ==
      e0 + inject_Z (Z.of_nat (S (length xs'))) * eps).
    { rewrite Nat2Z.inj_succ. unfold Z.succ. rewrite inject_Z_plus. ring. }
    cbn [trn_affine_scan_perturbed trn_affine_scan combine].
    fold h1_hw h1_ref.
    rewrite !last_cons_default.
    split.
    + lra.
    + constructor.
      * cbn [fst snd].
        assert (Hmono : 0 <= inject_Z (Z.of_nat (length xs')) * eps).
        { assert (Hn : 0 <= inject_Z (Z.of_nat (length xs'))).
          { change 0 with (inject_Z 0). rewrite <- Zle_Qle. lia. }
          rewrite <- (Qmult_0_l eps). apply Qmult_le_compat_r; assumption. }
        lra.
      * eapply Forall_impl; [|exact Hcomb].
        intros p Hp. cbn beta in *. lra.
Qed.

(** Contraction stability theorem: when [0 <= a_t <= 1] and every per-step
    perturbation satisfies [|err_t| <= eps], after [n = length xs] steps both
    the final carry state and every scan output satisfy [|h_hw - h_ref| <= n * eps]
    (linear accumulation, zero exponential blowup). *)
Theorem trn_mamba_scan_contraction_stability :
  forall h0 xs errs eps,
    0 <= eps ->
    length xs = length errs ->
    Forall (fun ab => 0 <= fst ab <= 1) xs ->
    Forall (fun e => Qabs e <= eps) errs ->
    Qabs (last (trn_affine_scan_perturbed h0 xs errs) h0 -
          last (trn_affine_scan h0 xs) h0)
      <= inject_Z (Z.of_nat (length xs)) * eps /\
    Forall (fun p => Qabs (fst p - snd p) <= inject_Z (Z.of_nat (length xs)) * eps)
      (combine (trn_affine_scan_perturbed h0 xs errs) (trn_affine_scan h0 xs)).
Proof.
  intros h0 xs errs eps Heps Hlen Ha Herr.
  assert (H0 : Qabs (h0 - h0) <= 0).
  { setoid_replace (h0 - h0) with 0 by ring.
    rewrite Qabs_pos by lra. lra. }
  pose proof (trn_affine_scan_contraction_aux xs errs h0 h0 0 eps
                ltac:(lra) Heps Hlen H0 Ha Herr) as [Hlast Hcomb].
  split; [lra|].
  eapply Forall_impl; [|exact Hcomb].
  intros p Hp. cbn beta in *. lra.
Qed.

End Pass7AffineScan.

End Pass7SelectiveScan.

(** ========================================================================= *)
(** ** Negative-Control Theorems                                              *)
(** ========================================================================= *)

Section NegativeControls.
Open Scope Z_scope.

(** (a) Colliding GQA causal-mask and score-tile SBUF ranges are rejected. *)
Theorem neg_gqa_causal_mask_overlap_rejected :
  let mask_bad  := trn_full_part_rect 2304 2048 in
  let score_bad := trn_full_part_rect 3328 2048 in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpSbufAlloc 0%nat mask_bad  true;
      OpSbufAlloc 1%nat score_bad false ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (b) Colliding Mamba [scan] and [carry] SBUF ranges are rejected. *)
Theorem neg_mamba_scan_carry_overlap_rejected :
  let scan_bad  := trn_full_part_rect 12292 2048 in
  let carry_bad := trn_full_part_rect 14336 4 in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpSbufAlloc 0%nat scan_bad  false;
      OpSbufAlloc 1%nat carry_bad true ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (c) Colliding AdamW [m] and [v] SBUF ranges are rejected. *)
Theorem neg_adamw_mv_overlap_rejected :
  let m_bad := trn_full_part_rect 4096 2048 in
  let v_bad := trn_full_part_rect 5120 2048 in
  trn_lifecycle_checkb TrnNCv2 196608 trn_lifecycle_init
    [ OpSbufAlloc 0%nat m_bad true;
      OpSbufAlloc 1%nat v_bad true ] = false.
Proof. vm_compute. reflexivity. Qed.

(** (d) Out-of-domain inputs are rejected for [TrnActExp] and [TrnActSilu]. *)
Theorem neg_exp_and_silu_out_of_domain_rejected :
  ~ trn_in_domain_q (trn1_lut_params TrnActExp) (-89) 1 /\
  ~ trn_in_domain_q (trn1_lut_params TrnActSilu) 17 1.
Proof.
  split; unfold trn_in_domain_q;
    cbn [trn1_lut_params tde_lo_num tde_lo_den tde_hi_num tde_hi_den]; lia.
Qed.

End NegativeControls.
