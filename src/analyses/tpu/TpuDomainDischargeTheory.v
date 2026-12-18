(** * Derived Domain-Discharge Proofs for Google TPU VPU Approximations.

    All theorems in this module are derived purely over [ZArith] without
    Reals axioms or admitted proofs:
    - Zero-premise Softmax / FlashAttention [reciprocal] domain discharge:
      for shifted exponentials in [[0, 1]] with at least one term equal to [1],
      the row sum [l_i] lies in [[1, N]], discharging [tpu_in_domain_q].
    - RMSNorm [rsqrt] domain discharge: for bounded inputs [|x_i| <= B] and
      [eps >= eps_min > 0], [mean(x_i^2) + eps] lies in [[eps_min, B^2 + eps]].
    - Negative controls showing [x = 0] is strictly outside any positive
      [reciprocal] / [rsqrt] domain [[lo, hi]] with [lo > 0]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.target Require Import TpuVpuApprox.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
Import ListNotations.
Open Scope Z_scope.

(** ** Softmax / FlashAttention [reciprocal] domain discharge *)

Local Lemma sum_nonneg_upper : forall scale terms,
  0 < scale ->
  Forall (fun t => 0 <= t <= scale) terms ->
  0 <= fold_right Z.add 0 terms <= Z.of_nat (length terms) * scale.
Proof.
  intros scale terms Hscale Hall.
  induction Hall as [|t rest Ht Hrest IH]; cbn [fold_right length]; [lia|].
  rewrite Nat2Z.inj_succ. nia.
Qed.

Local Lemma sum_ge_member : forall scale terms,
  Forall (fun t => 0 <= t <= scale) terms ->
  Exists (fun t => t = scale) terms ->
  scale <= fold_right Z.add 0 terms.
Proof.
  intros scale terms Hall Hex.
  induction Hall as [|t rest Ht Hrest IH]; inversion Hex as [? ? Heq | ? ? Hex']; subst; cbn [fold_right].
  - assert (0 <= fold_right Z.add 0 rest).
    { clear -Hrest. induction Hrest; cbn; lia. }
    lia.
  - specialize (IH Hex'). lia.
Qed.

Theorem tpu_softmax_sum_in_reciprocal_domain : forall env scale terms,
  0 < scale ->
  0 < tpu_lo_den env ->
  0 < tpu_hi_den env ->
  tpu_lo_num env <= tpu_lo_den env ->
  Z.of_nat (length terms) * tpu_hi_den env <= tpu_hi_num env ->
  Forall (fun t => 0 <= t <= scale) terms ->
  Exists (fun t => t = scale) terms ->
  tpu_in_domain_q env (fold_right Z.add 0 terms) scale.
Proof.
  intros env scale terms Hscale Hlo_den Hhi_den Hlo Hhi Hall Hex.
  pose proof (sum_nonneg_upper scale terms Hscale Hall) as [_ Hub].
  pose proof (sum_ge_member scale terms Hall Hex) as Hlb.
  unfold tpu_in_domain_q.
  repeat split; try assumption; nia.
Qed.

Theorem tpu_softmax_sum_in_tpu_vpu_reciprocal_domain : forall scale terms,
  0 < scale ->
  Z.of_nat (length terms) <= 1000000 ->
  Forall (fun t => 0 <= t <= scale) terms ->
  Exists (fun t => t = scale) terms ->
  tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) (fold_right Z.add 0 terms) scale.
Proof.
  intros scale terms Hscale Hlen Hall Hex.
  apply tpu_softmax_sum_in_reciprocal_domain; try assumption; cbn; lia.
Qed.

(** ** RMSNorm [rsqrt] domain discharge *)

Definition tpu_sum_squares (xs : list Z) : Z :=
  fold_right (fun x acc => x * x + acc) 0 xs.

Local Lemma square_le_bound : forall x B,
  0 <= B ->
  Z.abs x <= B ->
  0 <= x * x <= B * B.
Proof.
  intros x B HB Hx.
  split; [nia|].
  destruct (Z.le_gt_cases 0 x).
  - rewrite Z.abs_eq in Hx by lia. nia.
  - rewrite Z.abs_neq in Hx by lia. nia.
Qed.

Local Lemma sum_squares_bounds : forall B xs,
  0 <= B ->
  Forall (fun x => Z.abs x <= B) xs ->
  0 <= tpu_sum_squares xs <= Z.of_nat (length xs) * (B * B).
Proof.
  intros B xs HB Hall.
  induction Hall as [|x rest Hx Hrest IH]; unfold tpu_sum_squares in *; cbn [fold_right length]; [lia|].
  pose proof (square_le_bound x B HB Hx) as Hsq.
  rewrite Nat2Z.inj_succ. nia.
Qed.

Theorem tpu_rmsnorm_denom_in_rsqrt_domain : forall env scale B eps_scaled xs,
  0 < scale ->
  0 <= B ->
  0 < eps_scaled ->
  xs <> [] ->
  0 < tpu_lo_den env ->
  0 < tpu_hi_den env ->
  tpu_lo_num env * (scale * scale) <= eps_scaled * tpu_lo_den env ->
  (B * B + eps_scaled) * tpu_hi_den env <= tpu_hi_num env * (scale * scale) ->
  Forall (fun x => Z.abs x <= B) xs ->
  let n := Z.of_nat (length xs) in
  tpu_in_domain_q env (tpu_sum_squares xs + n * eps_scaled) (n * (scale * scale)).
Proof.
  intros env scale B eps_scaled xs Hscale HB Heps Hne Hlo_den Hhi_den Hlo Hhi Hall n.
  assert (Hn : 0 < n).
  { subst n. destruct xs as [|x rest]; [contradiction|cbn; lia]. }
  pose proof (sum_squares_bounds B xs HB Hall) as [Hsq_lo Hsq_hi].
  fold n in Hsq_hi.
  unfold tpu_in_domain_q.
  repeat split; try assumption; nia.
Qed.

Theorem tpu_rmsnorm_denom_in_tpu_vpu_rsqrt_domain : forall scale B eps_scaled xs,
  0 < scale ->
  0 <= B ->
  0 < eps_scaled ->
  xs <> [] ->
  scale * scale <= eps_scaled * 1000000 ->
  B * B + eps_scaled <= 1000000 * (scale * scale) ->
  Forall (fun x => Z.abs x <= B) xs ->
  let n := Z.of_nat (length xs) in
  tpu_in_domain_q (tpu_vpu_params TpuVpuRsqrt)
    (tpu_sum_squares xs + n * eps_scaled) (n * (scale * scale)).
Proof.
  intros scale B eps_scaled xs Hscale HB Heps Hne Hlo Hhi Hall n.
  refine (tpu_rmsnorm_denom_in_rsqrt_domain (tpu_vpu_params TpuVpuRsqrt)
            scale B eps_scaled xs Hscale HB Heps Hne _ _ _ _ Hall);
    cbn [tpu_vpu_params tpu_lo_num tpu_lo_den tpu_hi_num tpu_hi_den]; lia.
Qed.

(** ** Negative controls: zero is strictly outside any positive domain *)

Theorem neg_zero_outside_tpu_domain : forall env x_den,
  0 < tpu_lo_num env ->
  0 < x_den ->
  ~ tpu_in_domain_q env 0 x_den.
Proof.
  intros env x_den Hlo Hden [_ [_ [_ [Hge _]]]].
  nia.
Qed.

Theorem neg_zero_outside_tpu_vpu_reciprocal_domain :
  ~ tpu_in_domain_q (tpu_vpu_params TpuVpuRecip) 0 1.
Proof.
  apply neg_zero_outside_tpu_domain; cbn; lia.
Qed.

Theorem neg_zero_outside_tpu_vpu_rsqrt_domain :
  ~ tpu_in_domain_q (tpu_vpu_params TpuVpuRsqrt) 0 1.
Proof.
  apply neg_zero_outside_tpu_domain; cbn; lia.
Qed.
