(** * Signed rescaled online sums under any declared FP32 exponential.
    This is the signed numerator counterpart of [RescaledSum.v]. An online
    attention row keeps a running maximum [m] and accumulates a signed sum
    [O' = O * f + sum_(l < L) w_l * v_l] where [f = E(m - m')] (or [1] when
    [m' <= m]), [w_l = E(s_l - m')], and [v_l] may take arbitrary signs
    (permitting arbitrary cancellation, including a zero exact sum).

    Unlike [attention/SignedAccumulator.v], this library works for any declared
    exponential [E : Z -> Z] satisfying [softmax_exp_contract E eps] with
    [0 <= eps <= 1/1000] and imposes no bounded logit-span restriction: the
    subtraction rounding inside [E(fl(x - y))] is absorbed into the universal
    additive floor [exp_sub_abs eps <= (1 + eps) * u / ((1 - u) * 2.7182) + 2^-125]
    via [PolicyTelescoping.policy_weight_upper_excess] and
    [PolicyTelescoping.policy_weight_lower_deficit]. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.ir Require Import FloatingBits FloatingConversions FloatingCompute.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicySelection PolicyChains PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail.
Open Scope R_scope.

(** ** Universal signed error bound for [E(fl(x - y))] without logit-span caps *)
Definition exp_sub_abs (eps : R) : R :=
  (1 + eps) * (fp32_u / ((1 - fp32_u) * (27182 / 10000))) + policy_exp_floor.

Lemma exp_sub_abs_nonneg : forall eps, 0 <= eps -> 0 <= exp_sub_abs eps.
Proof.
  intros eps Eps; unfold exp_sub_abs.
  pose proof rescaled_constants as [[U0 U1] [_ [F0 _]]].
  assert (D : 0 <= fp32_u / ((1 - fp32_u) * (27182 / 10000))).
  { unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]. }
  nra.
Qed.

Lemma exp_sub_abs_bound : forall eps, 0 <= eps <= 1 / 1000 ->
  exp_sub_abs eps + policy_tiny <= (3 / 8) * fp32_u.
Proof.
  intros eps Eps; unfold exp_sub_abs.
  rewrite fp32_u_value, policy_exp_floor_value, policy_tiny_value.
  lra.
Qed.

Theorem contract_subtract_exp_signed_err : forall E eps x y,
  softmax_exp_contract E eps ->
  policy_finite x -> policy_finite y -> fp32_word_real x <= fp32_word_real y ->
  policy_finite (E (policy_subtract x y)) /\
  0 <= fp32_word_real (E (policy_subtract x y)) /\
  Rabs (fp32_word_real (E (policy_subtract x y)) - exp (fp32_word_real x - fp32_word_real y))
    <= eps * exp (fp32_word_real x - fp32_word_real y) + exp_sub_abs eps.
Proof.
  intros E eps x y Contract X Y Order.
  pose proof rescaled_constants as [[U0 U1] [_ [F0 _]]].
  pose proof (contract_eps _ _ Contract) as [E0 E1].
  destruct (contract_subtract_exp E eps x y Contract X Y Order) as [Fin [Nonneg [Lo Hi]]].
  split; [exact Fin | split; [exact Nonneg |]].
  set (d := fp32_word_real x - fp32_word_real y) in *.
  assert (DNeg : d <= 0) by (unfold d; lra).
  pose proof (policy_weight_upper_excess fp32_u d ltac:(lra) DNeg) as Excess.
  pose proof (policy_weight_lower_deficit fp32_u d ltac:(lra) DNeg) as Deficit.
  pose proof row_exp_one_lower as EOne.
  pose proof (exp_pos 1) as EPos.
  set (delta := fp32_u / ((1 - fp32_u) * (27182 / 10000))).
  assert (DeltaPos : 0 <= delta).
  { unfold delta, Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]. }
  assert (UpDelta : fp32_u / ((1 - fp32_u) * exp 1) <= delta).
  { unfold delta, Rdiv; apply Rmult_le_compat_l; [lra | apply Rinv_le_contravar; nra]. }
  assert (LoDelta : fp32_u / exp 1 <= delta).
  { unfold delta, Rdiv; apply Rmult_le_compat_l; [lra | apply Rinv_le_contravar; nra]. }
  assert (ExpUp : exp ((1 - fp32_u) * d) <= exp d + delta) by lra.
  assert (ExpLo : exp d - delta <= exp ((1 + fp32_u) * d)) by lra.
  unfold exp_sub_abs; fold delta.
  apply Rabs_le; split; nra.
Qed.

Lemma signed_exp_one_err : forall eps eta, 0 <= eps -> 0 <= eta ->
  policy_finite policy_one /\ 0 <= fp32_word_real policy_one /\
  Rabs (fp32_word_real policy_one - 1) <= eps * 1 + eta.
Proof.
  intros eps eta Eps Eta.
  destruct policy_one_finite as [One Val].
  split; [exact One | rewrite Val, Rminus_diag, Rabs_R0; split; lra].
Qed.

(** ** Signed rescaled accumulator state *)
Definition signed_rescaled_word (w : Z) (x mass k b : R) : Prop :=
  policy_finite w /\ Rabs x <= mass /\ Rabs (fp32_word_real w - x) <= (k - 1) * mass + b.

Lemma signed_rescaled_zero : signed_rescaled_word 0%Z 0 0 1 0.
Proof.
  destruct policy_zero_finite as [Fin Val].
  split; [exact Fin | rewrite Val, Rminus_diag, Rabs_R0; split; lra].
Qed.

Lemma signed_rescaled_mass_nonneg : forall w x mass k b,
  signed_rescaled_word w x mass k b -> 0 <= mass.
Proof.
  intros w x mass k b [_ [XM _]]; pose proof (Rabs_pos x); lra.
Qed.

Lemma signed_rescaled_size : forall w x mass k b,
  signed_rescaled_word w x mass k b -> Rabs (fp32_word_real w) <= k * mass + b.
Proof.
  intros w x mass k b [_ [XM Err]].
  pose proof (Rabs_triang x (fp32_word_real w - x)) as Tri.
  replace (x + (fp32_word_real w - x)) with (fp32_word_real w) in Tri by ring.
  lra.
Qed.

Lemma signed_rescaled_weaken : forall w x mass k b k' b',
  signed_rescaled_word w x mass k b -> k <= k' -> b <= b' ->
  signed_rescaled_word w x mass k' b'.
Proof.
  intros w x mass k b k' b' [Fin [XM Err]] K B.
  pose proof (Rabs_pos x).
  split; [exact Fin | split; [exact XM | nra]].
Qed.

(** ** Rescaling a signed accumulator by a factor word *)
Theorem signed_rescaled_rescale : forall acc x mass k b factor f eps eta,
  signed_rescaled_word acc x mass k b ->
  1 <= k -> 0 <= b -> 0 <= eps -> 0 <= eta ->
  policy_finite factor -> 0 <= fp32_word_real factor -> 0 <= f <= 1 ->
  Rabs (fp32_word_real factor - f) <= eps * f + eta ->
  (k * mass + b) * (1 + eps + eta) <= policy_overflow ->
  signed_rescaled_word (policy_multiply acc factor) (x * f) (mass * f)
    ((1 + fp32_u) * (1 + eps) * k)
    ((1 + fp32_u) * ((1 + eps + eta) * b + k * mass * eta) + policy_tiny).
Proof.
  intros acc x mass k b factor f eps eta State K B Eps Eta FFin FNonneg [F0 F1] FErr Room.
  pose proof (signed_rescaled_size _ _ _ _ _ State) as Size.
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ State) as Mass0.
  destruct State as [AFin [XM AErr]].
  set (a := fp32_word_real acc) in *.
  set (g := fp32_word_real factor) in *.
  pose proof (Rabs_pos a); pose proof (Rabs_pos x).
  pose proof rescaled_constants as [[U0 U1] _].
  apply Rabs_le_inv in FErr as [FLo FHi].
  assert (GHi : g <= (1 + eps) * f + eta) by lra.
  assert (GTop : (1 + eps) * f + eta <= 1 + eps + eta) by nra.
  assert (Mag : Rabs (a * g) <= (k * mass + b) * ((1 + eps) * f + eta)).
  { rewrite Rabs_mult, (Rabs_pos_eq g) by lra.
    apply Rmult_le_compat; try lra; nra. }
  assert (Overflow : Rabs (a * g) <= policy_overflow).
  { eapply Rle_trans; [exact Mag |].
    eapply Rle_trans; [| exact Room].
    apply Rmult_le_compat_l; [nra | exact GTop]. }
  destruct (policy_multiply_error _ _ AFin FFin Overflow) as [RFin [_ RRound]].
  fold a g in RRound.
  assert (Alg : Rabs (a * g - x * f) <=
    ((k - 1) * mass + b) * ((1 + eps) * f + eta) + mass * (eps * f + eta)).
  { replace (a * g - x * f) with ((a - x) * g + x * (g - f)) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite !Rabs_mult, (Rabs_pos_eq g) by lra.
    apply Rplus_le_compat.
    - apply Rmult_le_compat; try apply Rabs_pos; lra.
    - apply Rmult_le_compat; try apply Rabs_pos; [exact XM | apply Rabs_le; split; lra]. }
  split; [exact RFin | split].
  - rewrite Rabs_mult, (Rabs_pos_eq f) by lra; apply Rmult_le_compat_r; lra.
  - set (r := fp32_word_real (policy_multiply acc factor)) in *.
    replace (r - x * f) with ((r - a * g) + (a * g - x * f)) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    assert (UR : fp32_u * Rabs (a * g) <= fp32_u * ((k * mass + b) * ((1 + eps) * f + eta)))
      by (apply Rmult_le_compat_l; lra).
    assert (Bf : (1 + eps) * b * f <= (1 + eps) * b) by nra.
    assert (UBf : fp32_u * ((1 + eps) * b * f) <= fp32_u * ((1 + eps) * b))
      by (apply Rmult_le_compat_l; lra).
    nra.
Qed.

(** ** Accumulating one signed term via strict FMA *)
Theorem signed_rescaled_fma_step : forall acc x mass k b weight t value eps eta,
  signed_rescaled_word acc x mass k b ->
  1 + eps <= k -> 0 <= b -> 0 <= eps -> 0 <= eta ->
  policy_finite weight -> policy_finite value -> 0 <= fp32_word_real weight -> 0 <= t ->
  Rabs (fp32_word_real weight - t) <= eps * t + eta ->
  k * (mass + t * Rabs (fp32_word_real value)) + b + eta * Rabs (fp32_word_real value) <= policy_overflow ->
  signed_rescaled_word (policy_fma weight value acc)
    (x + t * fp32_word_real value) (mass + t * Rabs (fp32_word_real value))
    ((1 + fp32_u) * k)
    ((1 + fp32_u) * (b + eta * Rabs (fp32_word_real value)) + policy_tiny).
Proof.
  intros acc x mass k b weight t value eps eta State K B Eps Eta WFin VFin WNonneg T0 WErr Room.
  pose proof (signed_rescaled_size _ _ _ _ _ State) as Size.
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ State) as Mass0.
  destruct State as [AFin [XM AErr]].
  set (a := fp32_word_real acc) in *.
  set (g := fp32_word_real weight) in *.
  set (v := fp32_word_real value) in *.
  pose proof (Rabs_pos v); pose proof (Rabs_pos x); pose proof rescaled_constants as [[U0 U1] _].
  assert (GHi : g <= (1 + eps) * t + eta) by (apply Rabs_le_inv in WErr; lra).
  assert (GV : g * Rabs v <= k * (t * Rabs v) + eta * Rabs v).
  { assert (H1 : g * Rabs v <= ((1 + eps) * t + eta) * Rabs v) by (apply Rmult_le_compat_r; lra).
    assert (H2 : (1 + eps) * (t * Rabs v) <= k * (t * Rabs v)) by (apply Rmult_le_compat_r; nra).
    nra. }
  assert (Mag : Rabs (g * v + a) <= k * (mass + t * Rabs v) + b + eta * Rabs v).
  { eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult, (Rabs_pos_eq g) by lra.
    nra. }
  destruct (policy_fma_error _ _ _ WFin VFin AFin (Rle_trans _ _ _ Mag Room)) as [RFin [_ RRound]].
  fold a g v in RRound.
  split; [exact RFin | split].
  - eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult, (Rabs_pos_eq t) by lra; lra.
  - set (r := fp32_word_real (policy_fma weight value acc)) in *.
    replace (r - (x + t * v)) with ((r - (g * v + a)) + ((g - t) * v + (a - x))) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    pose proof (Rabs_triang ((g - t) * v) (a - x)) as Diff.
    rewrite Rabs_mult in Diff.
    assert (WE : Rabs (g - t) * Rabs v <= (eps * t + eta) * Rabs v) by (apply Rmult_le_compat_r; lra).
    assert (EK : eps * (t * Rabs v) <= (k - 1) * (t * Rabs v)) by (apply Rmult_le_compat_r; nra).
    assert (UR : fp32_u * Rabs (g * v + a) <= fp32_u * (k * (mass + t * Rabs v) + b + eta * Rabs v))
      by (apply Rmult_le_compat_l; lra).
    nra.
Qed.

(** ** Accumulating one signed term via unfused multiply-add *)
Theorem signed_rescaled_mul_add_step : forall acc x mass k b weight t value eps eta,
  signed_rescaled_word acc x mass k b ->
  (1 + fp32_u) * (1 + eps) <= k -> 0 <= b -> 0 <= eps -> 0 <= eta ->
  policy_finite weight -> policy_finite value -> 0 <= fp32_word_real weight -> 0 <= t ->
  Rabs (fp32_word_real weight - t) <= eps * t + eta ->
  k * (mass + t * Rabs (fp32_word_real value)) + b +
    (1 + fp32_u) * eta * Rabs (fp32_word_real value) + policy_tiny <= policy_overflow ->
  signed_rescaled_word (policy_add acc (policy_multiply weight value))
    (x + t * fp32_word_real value) (mass + t * Rabs (fp32_word_real value))
    ((1 + fp32_u) * k)
    ((1 + fp32_u) * (b + (1 + fp32_u) * eta * Rabs (fp32_word_real value) + policy_tiny)).
Proof.
  intros acc x mass k b weight t value eps eta State K B Eps Eta WFin VFin WNonneg T0 WErr Room.
  pose proof (signed_rescaled_size _ _ _ _ _ State) as Size.
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ State) as Mass0.
  destruct State as [AFin [XM AErr]].
  set (a := fp32_word_real acc) in *.
  set (g := fp32_word_real weight) in *.
  set (v := fp32_word_real value) in *.
  pose proof (Rabs_pos v); pose proof (Rabs_pos x).
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  assert (Keps : 1 + eps <= k) by nra.
  assert (GHi : g <= (1 + eps) * t + eta) by (apply Rabs_le_inv in WErr; lra).
  assert (GV : Rabs (g * v) <= ((1 + eps) * t + eta) * Rabs v).
  { rewrite Rabs_mult, (Rabs_pos_eq g) by lra; apply Rmult_le_compat_r; lra. }
  assert (MulOverflow : Rabs (g * v) <= policy_overflow).
  { assert (H1 : (1 + eps) * (t * Rabs v) <= k * (t * Rabs v)) by (apply Rmult_le_compat_r; nra).
    assert (H2 : 0 <= k * mass) by (apply Rmult_le_pos; lra).
    assert (H3 : eta * Rabs v <= (1 + fp32_u) * eta * Rabs v).
    { assert (0 <= eta * Rabs v) by (apply Rmult_le_pos; lra); nra. }
    lra. }
  destruct (policy_multiply_error _ _ WFin VFin MulOverflow) as [PFin [_ PRound]].
  fold g v in PRound.
  set (p := fp32_word_real (policy_multiply weight value)) in *.
  assert (PSize : Rabs p <= k * (t * Rabs v) + (1 + fp32_u) * eta * Rabs v + policy_tiny).
  { pose proof (Rabs_triang (g * v) (p - g * v)) as Tri.
    replace (g * v + (p - g * v)) with p in Tri by ring.
    assert (H1 : (1 + fp32_u) * Rabs (g * v) <= (1 + fp32_u) * (((1 + eps) * t + eta) * Rabs v))
      by (apply Rmult_le_compat_l; lra).
    assert (H2 : (1 + fp32_u) * (1 + eps) * (t * Rabs v) <= k * (t * Rabs v))
      by (apply Rmult_le_compat_r; nra).
    nra. }
  assert (PErr : Rabs (p - t * v) <= (k - 1) * (t * Rabs v) + (1 + fp32_u) * eta * Rabs v + policy_tiny).
  { replace (p - t * v) with ((p - g * v) + (g - t) * v) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult.
    assert (H1 : fp32_u * Rabs (g * v) <= fp32_u * (((1 + eps) * t + eta) * Rabs v))
      by (apply Rmult_le_compat_l; lra).
    assert (H2 : Rabs (g - t) * Rabs v <= (eps * t + eta) * Rabs v)
      by (apply Rmult_le_compat_r; lra).
    assert (H3 : ((1 + fp32_u) * (1 + eps) - 1) * (t * Rabs v) <= (k - 1) * (t * Rabs v))
      by (apply Rmult_le_compat_r; nra).
    nra. }
  assert (AddMag : Rabs (a + p) <= k * (mass + t * Rabs v) + b + (1 + fp32_u) * eta * Rabs v + policy_tiny).
  { eapply Rle_trans; [apply Rabs_triang |]; nra. }
  destruct (policy_add_relative _ _ AFin PFin (Rle_trans _ _ _ AddMag Room)) as [RFin [_ RRound]].
  fold a p in RRound.
  split; [exact RFin | split].
  - eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult, (Rabs_pos_eq t) by lra; lra.
  - set (r := fp32_word_real (policy_add acc (policy_multiply weight value))) in *.
    replace (r - (x + t * v)) with ((r - (a + p)) + ((a - x) + (p - t * v))) by ring.
    eapply Rle_trans; [apply Rabs_triang |].
    pose proof (Rabs_triang (a - x) (p - t * v)).
    assert (UR : fp32_u * Rabs (a + p) <=
      fp32_u * (k * (mass + t * Rabs v) + b + (1 + fp32_u) * eta * Rabs v + policy_tiny))
      by (apply Rmult_le_compat_l; lra).
    nra.
Qed.

(** ** Folding a tile of [L] signed FMA terms *)
Theorem signed_rescaled_fma_fold : forall L acc x mass k b (w v : nat -> Z) (t : nat -> R) eps eta radius,
  signed_rescaled_word acc x mass k b ->
  1 + eps <= k -> 0 <= b -> 0 <= eps -> 0 <= eta -> 0 <= radius ->
  (forall l, (l < L)%nat ->
    policy_finite (w l) /\ 0 <= fp32_word_real (w l) /\ 0 <= t l /\
    Rabs (fp32_word_real (w l) - t l) <= eps * t l + eta /\
    policy_finite (v l) /\ Rabs (fp32_word_real (v l)) <= radius) ->
  (1 + fp32_u) ^ L * k * (mass + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l)))) +
    (1 + fp32_u) ^ L * (b + INR L * (eta * radius + policy_tiny)) + eta * radius <= policy_overflow ->
  signed_rescaled_word
    (policy_fold (fun l a => policy_fma (w l) (v l) a) acc L)
    (x + policy_sum L (fun l => t l * fp32_word_real (v l)))
    (mass + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l))))
    ((1 + fp32_u) ^ L * k)
    ((1 + fp32_u) ^ L * (b + INR L * (eta * radius + policy_tiny))).
Proof.
  intros L acc x mass k b w v t eps eta radius Init K B Eps Eta Rad Terms Room.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ Init) as Mass0.
  assert (SumNonneg : forall m, (m <= L)%nat ->
    0 <= policy_sum m (fun l => t l * Rabs (fp32_word_real (v l))) /\
    policy_sum m (fun l => t l * Rabs (fp32_word_real (v l))) <=
      policy_sum L (fun l => t l * Rabs (fp32_word_real (v l)))).
  { intros m M; split.
    - apply policy_sum_nonneg; intros l Hl.
      destruct (Terms l ltac:(lia)) as [_ [_ [T0 _]]]; pose proof (Rabs_pos (fp32_word_real (v l))); nra.
    - apply policy_sum_prefix; [exact M |].
      intros l Hl; destruct (Terms l Hl) as [_ [_ [T0 _]]]; pose proof (Rabs_pos (fp32_word_real (v l))); nra. }
  assert (Inv : forall m, (m <= L)%nat ->
    signed_rescaled_word
      (policy_fold (fun l a => policy_fma (w l) (v l) a) acc m)
      (x + policy_sum m (fun l => t l * fp32_word_real (v l)))
      (mass + policy_sum m (fun l => t l * Rabs (fp32_word_real (v l))))
      ((1 + fp32_u) ^ m * k)
      ((1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)))).
  { induction m as [|m IH]; intros M.
    - cbn [policy_fold policy_sum pow INR]; rewrite !Rplus_0_r, Rmult_0_l, Rplus_0_r, !Rmult_1_l; exact Init.
    - pose proof (IH ltac:(lia)) as Prev.
      destruct (Terms m ltac:(lia)) as [WFin [WNonneg [T0 [WErr [VFin VRad]]]]].
      cbn [policy_fold policy_sum].
      rewrite <- !Rplus_assoc.
      pose proof (policy_pow_ge_one fp32_u m ltac:(lra)) as Pow1.
      pose proof (policy_pow_monotone fp32_u m L ltac:(lra) ltac:(lia)) as PowL.
      pose proof (pos_INR m) as M0.
      assert (ER0 : 0 <= eta * radius + policy_tiny) by (assert (0 <= eta * radius) by (apply Rmult_le_pos; lra); lra).
      assert (KM : 1 + eps <= (1 + fp32_u) ^ m * k) by nra.
      assert (BM : 0 <= (1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)))
        by (apply Rmult_le_pos; [lra | assert (0 <= INR m * (eta * radius + policy_tiny)) by (apply Rmult_le_pos; lra); lra]).
      assert (StepRoom :
        (1 + fp32_u) ^ m * k *
          (mass + policy_sum m (fun l => t l * Rabs (fp32_word_real (v l))) + t m * Rabs (fp32_word_real (v m))) +
        (1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)) +
        eta * Rabs (fp32_word_real (v m)) <= policy_overflow).
      { destruct (SumNonneg (S m) M) as [S0 SL]; cbn [policy_sum] in S0, SL.
        assert (H1 : (1 + fp32_u) ^ m * k *
          (mass + (policy_sum m (fun l => t l * Rabs (fp32_word_real (v l))) + t m * Rabs (fp32_word_real (v m))))
          <= (1 + fp32_u) ^ L * k * (mass + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l))))).
        { apply Rmult_le_compat; [nra | lra | nra | lra]. }
        assert (H2 : INR m <= INR L) by (apply le_INR; lia).
        assert (H2' : INR m * (eta * radius + policy_tiny) <= INR L * (eta * radius + policy_tiny))
          by (apply Rmult_le_compat_r; lra).
        assert (H3 : (1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)) <=
          (1 + fp32_u) ^ L * (b + INR L * (eta * radius + policy_tiny))).
        { apply Rmult_le_compat; [lra | assert (0 <= INR m * (eta * radius + policy_tiny)) by (apply Rmult_le_pos; lra); lra | exact PowL | lra]. }
        assert (H4 : eta * Rabs (fp32_word_real (v m)) <= eta * radius) by (apply Rmult_le_compat_l; lra).
        lra. }
      pose proof (signed_rescaled_fma_step _ _ _ _ _ (w m) (t m) (v m) eps eta
        Prev KM BM Eps Eta WFin VFin WNonneg T0 WErr StepRoom) as Step.
      eapply signed_rescaled_weaken; [exact Step | |].
      + cbn [pow]; right; ring.
      + cbn [pow]; rewrite S_INR.
        assert (HV : eta * Rabs (fp32_word_real (v m)) <= eta * radius) by (apply Rmult_le_compat_l; lra).
        assert (H1 : (1 + fp32_u) * ((1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)) +
          eta * Rabs (fp32_word_real (v m))) + policy_tiny
          <= (1 + fp32_u) * (1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)) +
             (1 + fp32_u) * (eta * radius + policy_tiny)) by nra.
        assert (H2 : (1 + fp32_u) * (eta * radius + policy_tiny) <=
          (1 + fp32_u) * (1 + fp32_u) ^ m * (eta * radius + policy_tiny)).
        { rewrite Rmult_assoc; apply Rmult_le_compat_l; [lra |].
          rewrite <- (Rmult_1_l (eta * radius + policy_tiny)) at 1; apply Rmult_le_compat_r; lra. }
        assert (H3 : (1 + fp32_u) * (1 + fp32_u) ^ m * (b + INR m * (eta * radius + policy_tiny)) +
          (1 + fp32_u) * (1 + fp32_u) ^ m * (eta * radius + policy_tiny) =
          (1 + fp32_u) * (1 + fp32_u) ^ m * (b + (INR m + 1) * (eta * radius + policy_tiny))) by ring.
        lra. }
  exact (Inv L (le_n L)).
Qed.

(** ** Full tile step: rescale + [L] signed FMA terms (signed counterpart of [rescaled_step]) *)
Definition signed_rescale_floor (k mass b eps eta : R) : R :=
  (1 + fp32_u) * ((1 + eps + eta) * b + k * mass * eta) + policy_tiny.

Theorem signed_rescaled_tile_fma_fold :
  forall L acc x mass k b factor f (w v : nat -> Z) (t : nat -> R) eps eta radius,
  signed_rescaled_word acc x mass k b ->
  1 <= k -> 0 <= b -> 0 <= eps -> 0 <= eta -> 0 <= radius ->
  policy_finite factor -> 0 <= fp32_word_real factor -> 0 <= f <= 1 ->
  Rabs (fp32_word_real factor - f) <= eps * f + eta ->
  (forall l, (l < L)%nat ->
    policy_finite (w l) /\ 0 <= fp32_word_real (w l) /\ 0 <= t l /\
    Rabs (fp32_word_real (w l) - t l) <= eps * t l + eta /\
    policy_finite (v l) /\ Rabs (fp32_word_real (v l)) <= radius) ->
  (k * mass + b) * (1 + eps + eta) <= policy_overflow ->
  (1 + fp32_u) ^ (S L) * (1 + eps) * k *
    (mass * f + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l)))) +
  (1 + fp32_u) ^ L * (signed_rescale_floor k mass b eps eta + INR L * (eta * radius + policy_tiny)) +
  eta * radius <= policy_overflow ->
  signed_rescaled_word
    (policy_fold (fun l a => policy_fma (w l) (v l) a) (policy_multiply acc factor) L)
    (x * f + policy_sum L (fun l => t l * fp32_word_real (v l)))
    (mass * f + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l))))
    ((1 + fp32_u) ^ (S L) * (1 + eps) * k)
    ((1 + fp32_u) ^ L * (signed_rescale_floor k mass b eps eta + INR L * (eta * radius + policy_tiny))).
Proof.
  intros L acc x mass k b factor f w v t eps eta radius
    State K B Eps Eta Rad FFin FNonneg FR FErr Terms MulRoom FoldRoom.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ State) as Mass0.
  pose proof (signed_rescaled_rescale acc x mass k b factor f eps eta
    State K B Eps Eta FFin FNonneg FR FErr MulRoom) as Rescaled.
  fold (signed_rescale_floor k mass b eps eta) in Rescaled.
  assert (K' : 1 + eps <= (1 + fp32_u) * (1 + eps) * k).
  { assert (H1 : 1 + eps <= (1 + fp32_u) * (1 + eps)) by nra.
    nra. }
  assert (B' : 0 <= signed_rescale_floor k mass b eps eta).
  { unfold signed_rescale_floor.
    assert (H1 : 0 <= k * mass) by (apply Rmult_le_pos; lra).
    assert (H2 : 0 <= k * mass * eta) by (apply Rmult_le_pos; lra).
    assert (H3 : 0 <= (1 + eps + eta) * b) by (apply Rmult_le_pos; lra).
    nra. }
  assert (FoldRoom' :
    (1 + fp32_u) ^ L * ((1 + fp32_u) * (1 + eps) * k) *
      (mass * f + policy_sum L (fun l => t l * Rabs (fp32_word_real (v l)))) +
    (1 + fp32_u) ^ L * (signed_rescale_floor k mass b eps eta + INR L * (eta * radius + policy_tiny)) +
    eta * radius <= policy_overflow).
  { replace ((1 + fp32_u) ^ L * ((1 + fp32_u) * (1 + eps) * k))
      with ((1 + fp32_u) ^ (S L) * (1 + eps) * k) by (cbn [pow]; ring).
    exact FoldRoom. }
  pose proof (signed_rescaled_fma_fold L (policy_multiply acc factor) (x * f) (mass * f)
    ((1 + fp32_u) * (1 + eps) * k) (signed_rescale_floor k mass b eps eta)
    w v t eps eta radius Rescaled K' B' Eps Eta Rad Terms FoldRoom') as Folded.
  eapply signed_rescaled_weaken; [exact Folded | cbn [pow]; right; ring | right; reflexivity].
Qed.

(** ** Normalizing a signed numerator by a positive online denominator *)
Theorem signed_rescaled_normalize_split :
  forall num den X A D k_n b_n k_d b_d radius,
  signed_rescaled_word num X A k_n b_n ->
  signed_rescaled_word den D D k_d b_d ->
  1 <= D -> 0 <= radius -> A <= radius * D ->
  1 <= k_n -> 0 <= b_n -> 1 <= k_d -> 0 <= b_d ->
  let delta_d := (k_d - 1) + b_d in
  delta_d < 1 ->
  (k_n * radius + b_n) / (1 - delta_d) <= policy_overflow ->
  policy_finite (policy_divide num den) /\
  Rabs (fp32_word_real (policy_divide num den) - X / D)
    <= ((1 + fp32_u) * k_n / (1 - delta_d) - 1) * (A / D) +
       (1 + fp32_u) * b_n / (1 - delta_d) + policy_tiny.
Proof.
  intros num den X A D k_n b_n k_d b_d radius
    [NFin [XA NErr]] [DFin [_ DErr]] D1 Rad AD Kn Bn Kd Bd delta_d DeltaLt Room.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  set (nw := fp32_word_real num) in *.
  set (dw := fp32_word_real den) in *.
  assert (A0 : 0 <= A) by (pose proof (Rabs_pos X); lra).
  assert (Delta0 : 0 <= delta_d) by (unfold delta_d; lra).
  assert (Derr_d : Rabs (dw - D) <= delta_d * D) by (unfold delta_d; nra).
  assert (Dlo : (1 - delta_d) * D <= dw) by (apply Rabs_le_inv in Derr_d; lra).
  assert (DwPos : 0 < dw) by nra.
  set (y := X / D); set (a := A / D); set (q := nw / dw).
  assert (YD : y * D = X) by (unfold y; field; lra).
  assert (AD' : a * D = A) by (unfold a; field; lra).
  assert (QW : q * dw = nw) by (unfold q; field; lra).
  assert (A_range : 0 <= a <= radius).
  { split; apply Rmult_le_reg_r with D; lra. }
  assert (Yabs : Rabs y <= a).
  { apply Rmult_le_reg_r with D; [lra |].
    rewrite AD'.
    replace (Rabs y * D) with (Rabs (y * D)) by (rewrite Rabs_mult, (Rabs_pos_eq D) by lra; ring).
    rewrite YD; exact XA. }
  assert (DiffMul : Rabs (q - y) * dw <= (k_n - 1 + delta_d) * A + b_n).
  { replace (Rabs (q - y) * dw) with (Rabs ((q - y) * dw))
      by (rewrite Rabs_mult, (Rabs_pos_eq dw) by lra; ring).
    replace ((q - y) * dw) with ((nw - X) + y * (D - dw)) by (rewrite <- QW, <- YD; ring).
    eapply Rle_trans; [apply Rabs_triang |].
    rewrite Rabs_mult, (Rabs_minus_sym D dw).
    assert (Yterm : Rabs y * Rabs (dw - D) <= a * (delta_d * D))
      by (apply Rmult_le_compat; try apply Rabs_pos; lra).
    replace (a * (delta_d * D)) with (delta_d * A) in Yterm by (rewrite <- AD'; ring).
    lra. }
  assert (DiffBound : Rabs (q - y) <= ((k_n - 1 + delta_d) * a + b_n) / (1 - delta_d)).
  { apply Rmult_le_reg_r with dw; [exact DwPos |].
    eapply Rle_trans; [exact DiffMul |].
    eapply Rle_trans with ((((k_n - 1 + delta_d) * a + b_n) / (1 - delta_d)) * ((1 - delta_d) * D)).
    - replace ((((k_n - 1 + delta_d) * a + b_n) / (1 - delta_d)) * ((1 - delta_d) * D))
        with ((k_n - 1 + delta_d) * (a * D) + b_n * D) by (field; lra).
      rewrite AD'; nra.
    - apply Rmult_le_compat_l; [| exact Dlo].
      unfold Rdiv; apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra]. }
  assert (Qabs : Rabs q <= (k_n * a + b_n) / (1 - delta_d)).
  { pose proof (Rabs_triang y (q - y)) as Tri.
    replace (y + (q - y)) with q in Tri by ring.
    assert (Sum : a + ((k_n - 1 + delta_d) * a + b_n) / (1 - delta_d) = (k_n * a + b_n) / (1 - delta_d))
      by (field; lra).
    lra. }
  assert (QRoom : Rabs q <= policy_overflow).
  { eapply Rle_trans; [exact Qabs |].
    eapply Rle_trans; [| exact Room].
    unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | nra]. }
  destruct (policy_divide_error num den NFin DFin ltac:(fold dw; lra) ltac:(fold nw dw q; exact QRoom))
    as [OutFin [_ OutRound]].
  fold nw dw q in OutRound.
  split; [exact OutFin | fold y a].
  set (out := fp32_word_real (policy_divide num den)) in *.
  replace (out - y) with ((out - q) + (q - y)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  assert (UR : fp32_u * Rabs q <= fp32_u * ((k_n * a + b_n) / (1 - delta_d)))
    by (apply Rmult_le_compat_l; lra).
  assert (Comb : fp32_u * ((k_n * a + b_n) / (1 - delta_d)) + policy_tiny +
    ((k_n - 1 + delta_d) * a + b_n) / (1 - delta_d) =
    ((1 + fp32_u) * k_n / (1 - delta_d) - 1) * a + (1 + fp32_u) * b_n / (1 - delta_d) + policy_tiny)
    by (field; lra).
  lra.
Qed.

Theorem signed_rescaled_normalize :
  forall num den X A D k b radius,
  signed_rescaled_word num X A k b ->
  signed_rescaled_word den D D k b ->
  1 <= D -> 0 <= radius -> A <= radius * D ->
  1 <= k -> 0 <= b ->
  let delta := (k - 1) + b in
  delta < 1 ->
  (k * radius + b) / (1 - delta) <= policy_overflow ->
  policy_finite (policy_divide num den) /\
  Rabs (fp32_word_real (policy_divide num den) - X / D)
    <= ((1 + fp32_u) * k / (1 - delta) - 1) * radius +
       (1 + fp32_u) * b / (1 - delta) + policy_tiny.
Proof.
  intros num den X A D k b radius Num Den D1 Rad AD K B delta DeltaLt Room.
  destruct (signed_rescaled_normalize_split num den X A D k b k b radius
    Num Den D1 Rad AD K B K B DeltaLt Room) as [Fin Err].
  cbv zeta in Err; fold delta in Err.
  split; [exact Fin |].
  pose proof rescaled_constants as [[U0 U1] _].
  assert (ADr : A / D <= radius) by (apply row_div_le; lra).
  assert (C0 : 0 <= (1 + fp32_u) * k / (1 - delta) - 1).
  { assert (H1 : 1 - delta <= (1 + fp32_u) * k) by (unfold delta; nra).
    assert (H2 : 1 <= (1 + fp32_u) * k / (1 - delta)) by (apply row_le_div; lra).
    lra. }
  assert (H3 : ((1 + fp32_u) * k / (1 - delta) - 1) * (A / D)
    <= ((1 + fp32_u) * k / (1 - delta) - 1) * radius) by (apply Rmult_le_compat_l; lra).
  lra.
Qed.

(** ** Causal [-inf] masking and online term/rescale helpers *)
Definition signed_online_term (E : Z -> Z) (s next : Z) : Z :=
  if policy_compare FloatOrderedLessEqual s policy_negative_infinity then 0%Z
  else E (policy_subtract s next).

Definition signed_online_rescale (E : Z -> Z) (m next : Z) : Z :=
  if policy_compare FloatOrderedLessEqual next m then policy_one
  else E (policy_subtract m next).

Lemma policy_subtract_neg_inf_finite : forall m,
  policy_finite m -> policy_subtract policy_negative_infinity m = policy_negative_infinity.
Proof. exact policy_subtract_from_negative_infinity. Qed.

Lemma policy_compare_neg_inf_self :
  policy_compare FloatOrderedLessEqual policy_negative_infinity policy_negative_infinity = true /\
  policy_compare FloatUnordered policy_negative_infinity policy_negative_infinity = false.
Proof. vm_compute; split; reflexivity. Qed.

Lemma policy_max_step_neg_inf_right : forall m,
  policy_finite m -> policy_max_step m policy_negative_infinity = m.
Proof.
  intros m M; unfold policy_max_step.
  rewrite (proj2 policy_compare_neg_inf_self).
  rewrite policy_compare_below_negative_infinity by exact M.
  reflexivity.
Qed.

Lemma policy_max_step_neg_inf_both :
  policy_max_step policy_negative_infinity policy_negative_infinity = policy_negative_infinity.
Proof. vm_compute; reflexivity. Qed.

Lemma signed_online_term_finite : forall E s next,
  policy_finite s -> signed_online_term E s next = E (policy_subtract s next).
Proof.
  intros E s next SFin; unfold signed_online_term.
  rewrite policy_compare_above_negative_infinity by exact SFin; reflexivity.
Qed.

Lemma causal_masked_term_zero : forall E eps m,
  softmax_exp_contract E eps ->
  signed_online_term E policy_negative_infinity m = 0%Z /\
  (policy_finite m -> E (policy_subtract policy_negative_infinity m) = 0%Z).
Proof.
  intros E eps m Contract; split.
  - unfold signed_online_term; rewrite (proj1 policy_compare_neg_inf_self); reflexivity.
  - intros M; rewrite policy_subtract_neg_inf_finite by exact M.
    exact (contract_negative_infinity _ _ Contract).
Qed.

Lemma signed_online_rescale_from_neg_inf : forall E eps next,
  softmax_exp_contract E eps -> policy_finite next ->
  signed_online_rescale E policy_negative_infinity next = 0%Z.
Proof.
  intros E eps next Contract NFin; unfold signed_online_rescale.
  rewrite policy_compare_above_negative_infinity by exact NFin; cbn.
  rewrite policy_subtract_neg_inf_finite by exact NFin.
  exact (contract_negative_infinity _ _ Contract).
Qed.

Theorem signed_online_rescale_err : forall E eps m next,
  softmax_exp_contract E eps ->
  policy_finite m -> policy_finite next -> fp32_word_real m <= fp32_word_real next ->
  policy_finite (signed_online_rescale E m next) /\
  0 <= fp32_word_real (signed_online_rescale E m next) /\
  Rabs (fp32_word_real (signed_online_rescale E m next) - exp (fp32_word_real m - fp32_word_real next))
    <= eps * exp (fp32_word_real m - fp32_word_real next) + exp_sub_abs eps.
Proof.
  intros E eps m next Contract MFin NFin Order; unfold signed_online_rescale.
  pose proof (contract_eps _ _ Contract) as [E0 _].
  destruct (policy_compare FloatOrderedLessEqual next m) eqn:Cmp.
  - apply (proj1 (policy_less_equal_real _ _ NFin MFin)) in Cmp.
    replace (fp32_word_real m - fp32_word_real next) with 0 by lra.
    rewrite exp_0.
    apply signed_exp_one_err; [exact E0 | apply exp_sub_abs_nonneg; exact E0].
  - exact (contract_subtract_exp_signed_err E eps m next Contract MFin NFin Order).
Qed.

Lemma causal_masked_fma_noop : forall v acc,
  policy_finite v -> policy_finite acc -> Rabs (fp32_word_real acc) <= policy_overflow ->
  policy_finite (policy_fma 0%Z v acc) /\
  fp32_word_real (policy_fma 0%Z v acc) = fp32_word_real acc.
Proof.
  intros v acc VFin AFin Bound.
  destruct policy_zero_finite as [ZFin ZVal].
  assert (Room : Rabs (fp32_word_real 0%Z * fp32_word_real v + fp32_word_real acc) <= policy_overflow).
  { rewrite ZVal, Rmult_0_l, Rplus_0_l; exact Bound. }
  destruct (policy_fma_error 0%Z v acc ZFin VFin AFin Room) as [Fin [Val _]].
  split; [exact Fin |].
  rewrite Val, ZVal, Rmult_0_l, Rplus_0_l.
  apply policy_round_format, policy_word_format.
Qed.
