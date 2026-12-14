(** * Layer-1 source-bound numerical policy for split-K GEMM decompositions.

    Lifted from [bench/problems/kernelbench_large_k_matmul/NumericalPolicy.v]
    (Layer 9) into Layer 1 ([Kcert.Analyses.numerics]) so it depends only on
    Layer-0 [Kcert.Spec.*] modules and can be referenced across the compiler
    stack for [Session.expand(..., via="split_k")].

    [split_bound] holds for every finite input word whose absolute product
    sum [T = sum |a_k b_k|] is at most [2^120] (excluding overflow):
      [|C - sum a_k b_k| <= ((1+u)^(S+KS) - 1) T + S KS (1+u)^(S+KS) 2^-150]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lists.List Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingArithmetic FlocqBridge FloatingExpInput FloatingApproxRounding
  PolicySums PolicyOperations PolicyBracket PolicyChains.
Import ListNotations.
Open Scope R_scope.

(** [a q k] and [b q k] are the A and B words of slice [q], position [k]. *)
Definition split_slice width (a b : nat -> nat -> Z) q :=
  policy_fma_chain (a q) (b q) width.

Definition split_output slices width (a b : nat -> nat -> Z) :=
  policy_fold (fun q acc => policy_add acc (split_slice width a b q)) 0%Z slices.

Definition split_exact slices width (a b : nat -> nat -> Z) :=
  policy_sum slices (fun q => policy_product_sum (a q) (b q) width).

Definition split_abs slices width (a b : nat -> nat -> Z) :=
  policy_sum slices (fun q => policy_product_abs (a q) (b q) width).

Lemma split_slice_abs_nonneg : forall width (a b : nat -> nat -> Z) q,
  0 <= policy_product_abs (a q) (b q) width.
Proof.
  intros width a b q; apply policy_sum_nonneg; intros; apply Rabs_pos.
Qed.

Theorem split_bound : forall slices width (a b : nat -> nat -> Z),
  (forall q k, (q < slices)%nat -> (k < width)%nat -> policy_finite (a q k) /\ policy_finite (b q k)) ->
  INR (slices + width) * fp32_u <= /2 ->
  split_abs slices width a b <= bpow radix2 120 ->
  policy_finite (split_output slices width a b) /\
  Rabs (fp32_word_real (split_output slices width a b) - split_exact slices width a b) <=
    ((1 + fp32_u) ^ (slices + width) - 1) * split_abs slices width a b +
    INR slices * (INR width * (1 + fp32_u) ^ (slices + width) * policy_tiny).
Proof.
  intros slices width a b Words Small Total.
  pose proof policy_u_range as U; pose proof policy_constants_positive as [_ [Tiny _]].
  assert (Pow : forall m, (m <= slices + width)%nat -> 1 <= (1 + fp32_u) ^ m <= 2).
  { intros m M; split; [apply policy_pow_ge_one; lra|].
    pose proof (policy_pow_upper fp32_u m ltac:(lra)) as E.
    assert (INR m * fp32_u <= /2).
    { eapply Rle_trans; [|exact Small]; apply Rmult_le_compat_r; [lra|apply le_INR; exact M]. }
    assert (exp (INR m * fp32_u) <= exp (/2)) by (apply policy_exp_monotone; lra).
    assert (exp (/2) <= /(1 - /2)) by (apply policy_exp_small_upper; lra).
    lra. }
  assert (NS : INR slices <= INR (slices + width)) by (apply le_INR; lia).
  assert (NK : INR width <= INR (slices + width)) by (apply le_INR; lia).
  assert (Count : INR (slices + width) <= 8388608).
  { apply Rmult_le_reg_r with fp32_u; [lra|rewrite fp32_u_value in *; lra]. }
  pose proof (pos_INR slices); pose proof (pos_INR width).
  rewrite policy_tiny_value in Tiny |- *.
  assert (Overflow : bpow radix2 120 * 4 + 16777218 * (8388608 * 2 * /1427247692705959881058285969449495136382746624) <= policy_overflow).
  { unfold policy_overflow; change (bpow radix2 120) with 1329227995784915872903807060280344576; lra. }
  assert (B120 : 0 < bpow radix2 120) by apply bpow_gt_0.
  assert (Slice : forall q, (q < slices)%nat -> policy_finite (split_slice width a b q) /\
    Rabs (fp32_word_real (split_slice width a b q) - policy_product_sum (a q) (b q) width) <=
    ((1 + fp32_u) ^ width - 1) * policy_product_abs (a q) (b q) width +
    INR width * (1 + fp32_u) ^ width * /1427247692705959881058285969449495136382746624).
  { intros q Q; rewrite <- policy_tiny_value; apply policy_fma_chain_error.
    - intros k K; exact (Words q k Q K).
    - rewrite policy_tiny_value.
      assert (TQ : policy_product_abs (a q) (b q) width <= split_abs slices width a b).
      { unfold split_abs; apply (policy_sum_term slices (fun q => policy_product_abs (a q) (b q) width) q Q).
        intros; apply (split_slice_abs_nonneg width a b). }
      destruct (Pow width ltac:(lia)) as [_ P2].
      pose proof (split_slice_abs_nonneg width a b q).
      assert ((1 + fp32_u) ^ width * policy_product_abs (a q) (b q) width <= 2 * bpow radix2 120) by nra.
      assert ((INR width + 1) * (1 + fp32_u) ^ width <= 16777218) by nra.
      assert ((INR width + 1) * (1 + fp32_u) ^ width * /1427247692705959881058285969449495136382746624 <=
        16777218 * /1427247692705959881058285969449495136382746624) by (apply Rmult_le_compat_r; lra).
      lra. }
  set (alpha := (1 + fp32_u) ^ width - 1).
  set (beta := INR width * (1 + fp32_u) ^ width * /1427247692705959881058285969449495136382746624).
  assert (A0 : 0 <= alpha) by (unfold alpha; pose proof (Pow width ltac:(lia)); lra).
  assert (B0 : 0 <= beta) by (unfold beta; pose proof (Pow width ltac:(lia)); apply Rmult_le_pos; [nra|lra]).
  destruct (policy_add_fold_error (split_slice width a b) (fun q => policy_product_sum (a q) (b q) width)
    (fun q => policy_product_abs (a q) (b q) width) alpha beta slices A0 B0) as [Finite Error].
  - intros q Q; exact (proj1 (Slice q Q)).
  - intros q _; apply policy_sum_abs_le; intros; lra.
  - intros q Q; exact (proj2 (Slice q Q)).
  - fold (split_abs slices width a b).
    destruct (Pow slices ltac:(lia)) as [PS0 PS]; destruct (Pow width ltac:(lia)) as [PK0 PK].
    assert (1 + alpha <= 2) by (unfold alpha; lra).
    assert (0 <= split_abs slices width a b) by (apply policy_sum_nonneg; intros; apply (split_slice_abs_nonneg width a b)).
    assert ((1 + fp32_u) ^ slices * (1 + alpha) <= 4) by nra.
    assert ((1 + fp32_u) ^ slices * (1 + alpha) * split_abs slices width a b <= 4 * bpow radix2 120) by nra.
    assert (beta <= 8388608 * 2 * /1427247692705959881058285969449495136382746624).
    { unfold beta; apply Rmult_le_compat_r; [lra|nra]. }
    assert ((INR slices + 1) * (1 + fp32_u) ^ slices <= 16777218) by nra.
    assert ((INR slices + 1) * (1 + fp32_u) ^ slices * beta <=
      16777218 * (8388608 * 2 * /1427247692705959881058285969449495136382746624)).
    { apply Rmult_le_compat; [nra|lra|lra|lra]. }
    lra.
  - split; [exact Finite|].
    fold (split_abs slices width a b) in Error; unfold split_output.
    replace ((1 + fp32_u) ^ slices * (1 + alpha)) with ((1 + fp32_u) ^ (slices + width)) in Error
      by (unfold alpha; rewrite pow_add; ring).
    unfold beta in Error.
    replace (INR slices * (1 + fp32_u) ^ slices * (INR width * (1 + fp32_u) ^ width * /1427247692705959881058285969449495136382746624))
      with (INR slices * (INR width * (1 + fp32_u) ^ (slices + width) * /1427247692705959881058285969449495136382746624))
      in Error by (rewrite pow_add; ring).
    exact Error.
Qed.
