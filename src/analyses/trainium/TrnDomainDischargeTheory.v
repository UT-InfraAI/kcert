(** * Derived Domain-Discharge Proofs for Trainium LUT Activations.

    All theorems in this module are derived purely over [ZArith] without
    Reals axioms or admitted proofs:
    - Zero-premise Softmax / FlashAttention [reciprocal] domain discharge:
      for shifted exponentials in [[0, 1]] with at least one term equal to [1],
      the row sum [l_i] lies in [[1, N]], discharging [trn_in_domain_q].
    - RMSNorm [rsqrt] domain discharge: for bounded inputs [|x_i| <= B] and
      [eps >= eps_min > 0], [mean(x_i^2) + eps] lies in [[eps_min, B^2 + eps]].
    - Negative control showing [x = 0] is strictly outside any positive
      reciprocal domain [[lo, hi]] with [lo > 0]. *)

From Stdlib Require Import ZArith.ZArith Lists.List Lia.
From Kcert.Spec.target Require Import TrnVectorActivation.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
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

Theorem trn_softmax_sum_in_reciprocal_domain : forall env scale terms,
  0 < scale ->
  0 < tde_lo_den env ->
  0 < tde_hi_den env ->
  tde_lo_num env <= tde_lo_den env ->
  Z.of_nat (length terms) * tde_hi_den env <= tde_hi_num env ->
  Forall (fun t => 0 <= t <= scale) terms ->
  Exists (fun t => t = scale) terms ->
  trn_in_domain_q env (fold_right Z.add 0 terms) scale.
Proof.
  intros env scale terms Hscale Hlo_den Hhi_den Hlo Hhi Hall Hex.
  pose proof (sum_nonneg_upper scale terms Hscale Hall) as [_ Hub].
  pose proof (sum_ge_member scale terms Hall Hex) as Hlb.
  unfold trn_in_domain_q.
  repeat split; try assumption; nia.
Qed.

Theorem trn_softmax_sum_in_trn1_reciprocal_domain : forall scale terms,
  0 < scale ->
  Z.of_nat (length terms) <= 1000000 ->
  Forall (fun t => 0 <= t <= scale) terms ->
  Exists (fun t => t = scale) terms ->
  trn_in_domain_q (trn1_lut_params TrnActRecipVector) (fold_right Z.add 0 terms) scale.
Proof.
  intros scale terms Hscale Hlen Hall Hex.
  apply trn_softmax_sum_in_reciprocal_domain; try assumption; cbn; lia.
Qed.

(** ** RMSNorm [rsqrt] domain discharge *)

Definition trn_sum_squares (xs : list Z) : Z :=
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
  0 <= trn_sum_squares xs <= Z.of_nat (length xs) * (B * B).
Proof.
  intros B xs HB Hall.
  induction Hall as [|x rest Hx Hrest IH]; unfold trn_sum_squares in *; cbn [fold_right length]; [lia|].
  pose proof (square_le_bound x B HB Hx) as Hsq.
  rewrite Nat2Z.inj_succ. nia.
Qed.

Theorem trn_rmsnorm_denom_in_rsqrt_domain : forall env scale B eps_scaled xs,
  0 < scale ->
  0 <= B ->
  0 < eps_scaled ->
  xs <> [] ->
  0 < tde_lo_den env ->
  0 < tde_hi_den env ->
  tde_lo_num env * (scale * scale) <= eps_scaled * tde_lo_den env ->
  (B * B + eps_scaled) * tde_hi_den env <= tde_hi_num env * (scale * scale) ->
  Forall (fun x => Z.abs x <= B) xs ->
  let n := Z.of_nat (length xs) in
  trn_in_domain_q env (trn_sum_squares xs + n * eps_scaled) (n * (scale * scale)).
Proof.
  intros env scale B eps_scaled xs Hscale HB Heps Hne Hlo_den Hhi_den Hlo Hhi Hall n.
  assert (Hn : 0 < n).
  { subst n. destruct xs as [|x rest]; [contradiction|cbn; lia]. }
  pose proof (sum_squares_bounds B xs HB Hall) as [Hsq_lo Hsq_hi].
  fold n in Hsq_hi.
  unfold trn_in_domain_q.
  repeat split; try assumption; nia.
Qed.

(** ** Negative control: zero is strictly outside any positive reciprocal domain *)

Theorem neg_zero_outside_reciprocal_domain : forall env x_den,
  0 < tde_lo_num env ->
  0 < x_den ->
  ~ trn_in_domain_q env 0 x_den.
Proof.
  intros env x_den Hlo Hden [_ [_ [_ [Hge _]]]].
  nia.
Qed.

Theorem neg_zero_outside_trn1_reciprocal_domain :
  ~ trn_in_domain_q (trn1_lut_params TrnActRecipVector) 0 1.
Proof.
  apply neg_zero_outside_reciprocal_domain; cbn; lia.
Qed.
