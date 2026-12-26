(** * Target-agnostic tiled online attention over any declared FP32 exponential.
    This module models a single query row of tiled online attention (FlashAttention
    recurrence) with variable tile widths [width : nat -> nat] over [tiles] tiles,
    parameterized by an arbitrary declared exponential [E : Z -> Z] satisfying
    [softmax_exp_contract E eps] ([0 <= eps <= 1/1000]), and proves:
    - [oa_run_invariant]: inductive accumulator error bound for both the signed
      numerator [oa_num_run] and positive denominator [oa_den_run], with no
      bounded logit-span restriction;
    - [oa_row_bound]: finiteness and real error bracket of [oa_output] against
      [oa_exact_mean] for arbitrary value radius [1 <= radius];
    - [oa_three_stage_bound]: finiteness and real error bracket of the plain
      three-stage reference [oa_three_stage_reference] against [oa_exact_mean];
    - [oa_vs_three_stage]: triangle-inequality refinement between tiled online
      attention and the three-stage reference;
    - [oa_causal_prefix_refines]: causal masking refinement when clamping to
      [live] active keys ([1 <= live <= kv_len]);
    - [oa_max_causal_masked], [oa_run_causal_masked_real],
      [oa_three_stage_causal_masked_eq], [oa_causal_masked_output_bound], and
      [oa_causal_masked_vs_three_stage]: end-to-end [-inf]-masked causal
      refinement for fixed uniform [tile_kv] diagonal-clamped tiles, full
      unpruned KV loops, and full-KV [-inf]-masked three-stage attention. *)
From Stdlib Require Import ZArith.ZArith Reals.Reals Lia Lra Psatz.
From Flocq.Core Require Import Core.
From Kcert.Spec.numerics Require Import FloatingExpInput FloatingApproxRounding
 PolicySums PolicyOperations PolicySelection PolicyChains PolicySoftmax
 PolicyBracket PolicyTelescoping.
From Kcert.Numerics.online Require Import ExpContract RescaledSum RowTail
 OnlineSoftmax ThreePass RescaledSignedSum.
Open Scope R_scope.

(** ** Tiled online attention model *)
Fixpoint oa_count (width : nat -> nat) (tiles : nat) : nat :=
  match tiles with
  | O => O
  | S t => (oa_count width t + width t)%nat
  end.

Definition oa_key (width : nat -> nat) (tile j : nat) : nat :=
  (oa_count width tile + j)%nat.

Definition oa_term (E : Z -> Z) (s next : Z) : Z :=
  signed_online_term E s next.

Definition oa_rescale (E : Z -> Z) (m next : Z) : Z :=
  signed_online_rescale E m next.

Fixpoint oa_max (width : nat -> nat) (score : nat -> Z) (tiles : nat) : Z :=
  match tiles with
  | O => policy_negative_infinity
  | S t => policy_max_fold (oa_max width score t) (width t) (fun j => score (oa_key width t j))
  end.

Definition oa_tile_fma (E : Z -> Z) (width : nat -> nat) (score value : nat -> Z)
    (tile : nat) (acc : Z) (n : nat) : Z :=
  let m := oa_max width score tile in
  let m' := oa_max width score (S tile) in
  policy_fold
    (fun l a => policy_fma (oa_term E (score (oa_key width tile l)) m')
                           (value (oa_key width tile l)) a)
    (policy_multiply acc (oa_rescale E m m'))
    n.

Fixpoint oa_num_run (E : Z -> Z) (width : nat -> nat) (score value : nat -> Z) (tiles : nat) : Z :=
  match tiles with
  | O => 0%Z
  | S t => oa_tile_fma E width score value t (oa_num_run E width score value t) (width t)
  end.

Definition oa_den_run (E : Z -> Z) (width : nat -> nat) (score : nat -> Z) (tiles : nat) : Z :=
  oa_num_run E width score (fun _ => policy_one) tiles.

Definition oa_output (E : Z -> Z) (width : nat -> nat) (score value : nat -> Z) (tiles : nat) : Z :=
  policy_divide (oa_num_run E width score value tiles) (oa_den_run E width score tiles).

(** ** Exact real attention mean and three-stage reference *)
Definition oa_mass (n : nat) (score : nat -> Z) (v : nat -> R) (mu : R) : R :=
  policy_sum n (fun j => exp (fp32_word_real (score j) - mu) * v j).

Definition oa_exact_mean (n : nat) (score : nat -> Z) (v : nat -> R) : R :=
  oa_mass n score v 0 / oa_mass n score (fun _ => 1) 0.

Definition oa_causal_weight (live : nat) (score : nat -> Z) (mu : R) (j : nat) : R :=
  if Nat.ltb j live then exp (fp32_word_real (score j) - mu) else 0.

Definition oa_causal_mass (kv_len live : nat) (score : nat -> Z) (v : nat -> R) (mu : R) : R :=
  policy_sum kv_len (fun j => oa_causal_weight live score mu j * v j).

Definition oa_causal_exact_mean (kv_len live : nat) (score : nat -> Z) (v : nat -> R) : R :=
  oa_causal_mass kv_len live score v 0 / oa_causal_mass kv_len live score (fun _ => 1) 0.

Definition oa_causal_mask_score (live : nat) (score : nat -> Z) (k : nat) : Z :=
  if Nat.ltb k live then score k else policy_negative_infinity.

Definition oa_three_stage_reference (E : Z -> Z) (n : nat) (score value : nat -> Z) : Z :=
  policy_fma_chain (three_output E n score) value n.

(** ** Uniform tiling helpers *)
Definition oa_tile_count (live tile_kv : nat) : nat :=
  ((live + tile_kv - 1) / tile_kv)%nat.

Definition oa_tile_width (live tile_kv t : nat) : nat :=
  Nat.min tile_kv (live - t * tile_kv).

Lemma oa_count_mono : forall width s t, (s <= t)%nat ->
  (oa_count width s <= oa_count width t)%nat.
Proof. intros width s t H; induction H; cbn; lia. Qed.

Lemma oa_count_pos : forall width tiles, (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) -> (0 < oa_count width tiles)%nat.
Proof.
  intros width tiles T W; destruct tiles as [|t]; [lia |].
  specialize (W t ltac:(lia)); cbn [oa_count]; lia.
Qed.

Lemma oa_tile_count_pos : forall live tile_kv,
  (0 < live)%nat -> (0 < tile_kv)%nat -> (0 < oa_tile_count live tile_kv)%nat.
Proof.
  intros live tile_kv L T; unfold oa_tile_count.
  apply Nat.div_str_pos; lia.
Qed.

Lemma oa_tile_count_mono : forall live1 live2 tile_kv,
  (live1 <= live2)%nat -> (0 < tile_kv)%nat ->
  (oa_tile_count live1 tile_kv <= oa_tile_count live2 tile_kv)%nat.
Proof.
  intros live1 live2 tile_kv Le T; unfold oa_tile_count.
  apply Nat.Div0.div_le_mono; lia.
Qed.

Lemma oa_tile_width_pos : forall live tile_kv t,
  (0 < live)%nat -> (0 < tile_kv)%nat -> (t < oa_tile_count live tile_kv)%nat ->
  (0 < oa_tile_width live tile_kv t)%nat.
Proof.
  intros live tile_kv t L T Ht; unfold oa_tile_count in Ht; unfold oa_tile_width.
  assert (H1 : (S t <= (live + tile_kv - 1) / tile_kv)%nat) by lia.
  pose proof (Nat.div_mod (live + tile_kv - 1) tile_kv ltac:(lia)) as DM.
  pose proof (Nat.mod_upper_bound (live + tile_kv - 1) tile_kv ltac:(lia)) as Mod.
  assert (H2 : (S t * tile_kv <= live + tile_kv - 1)%nat) by nia.
  lia.
Qed.

Lemma oa_count_uniform_partial : forall live tile_kv t,
  (0 < tile_kv)%nat ->
  oa_count (oa_tile_width live tile_kv) t = Nat.min live (t * tile_kv).
Proof.
  intros live tile_kv t T; induction t as [|t IH].
  - cbn; lia.
  - cbn [oa_count]; rewrite IH; unfold oa_tile_width; lia.
Qed.

Lemma oa_count_uniform : forall live tile_kv,
  (0 < live)%nat -> (0 < tile_kv)%nat ->
  oa_count (oa_tile_width live tile_kv) (oa_tile_count live tile_kv) = live.
Proof.
  intros live tile_kv L T; rewrite oa_count_uniform_partial by exact T.
  unfold oa_tile_count.
  pose proof (Nat.div_mod (live + tile_kv - 1) tile_kv ltac:(lia)) as DM.
  pose proof (Nat.mod_upper_bound (live + tile_kv - 1) tile_kv ltac:(lia)) as Mod.
  assert (H : (live <= ((live + tile_kv - 1) / tile_kv) * tile_kv)%nat) by nia.
  lia.
Qed.

Lemma oa_term_neg_inf : forall E eps m,
  softmax_exp_contract E eps -> oa_term E policy_negative_infinity m = 0%Z.
Proof.
  intros E eps m Contract; unfold oa_term; exact (proj1 (causal_masked_term_zero E eps m Contract)).
Qed.

(** ** Exact mass and mean identities *)
Lemma oa_mass_shift : forall n score v mu nu,
  oa_mass n score v mu * exp (mu - nu) = oa_mass n score v nu.
Proof.
  intros n score v mu nu; unfold oa_mass.
  rewrite Rmult_comm, <- policy_sum_scale.
  apply policy_sum_ext; intros j _.
  rewrite <- Rmult_assoc, <- exp_plus.
  replace (mu - nu + (fp32_word_real (score j) - mu)) with (fp32_word_real (score j) - nu) by ring.
  reflexivity.
Qed.

Lemma oa_mass_abs_bound : forall n score v mu radius,
  0 <= radius ->
  (forall j, (j < n)%nat -> fp32_word_real (score j) <= mu /\ Rabs (v j) <= radius) ->
  oa_mass n score (fun j => Rabs (v j)) mu <= INR n * radius.
Proof.
  intros n score v mu radius Rad H; unfold oa_mass.
  apply policy_sum_bounded; intros j J.
  destruct (H j J) as [S V].
  assert (E : exp (fp32_word_real (score j) - mu) <= 1)
    by (rewrite <- exp_0; apply policy_exp_monotone; lra).
  pose proof (exp_pos (fp32_word_real (score j) - mu)); pose proof (Rabs_pos (v j)); nra.
Qed.

Lemma oa_mass_den_pos : forall n score mu,
  (0 < n)%nat -> 0 < oa_mass n score (fun _ => 1) mu.
Proof.
  intros n score mu N; unfold oa_mass; destruct n as [|n]; [lia |].
  cbn [policy_sum].
  assert (H : 0 <= policy_sum n (fun j => exp (fp32_word_real (score j) - mu) * 1)).
  { apply policy_sum_nonneg; intros j _; pose proof (exp_pos (fp32_word_real (score j) - mu)); lra. }
  pose proof (exp_pos (fp32_word_real (score n) - mu)); lra.
Qed.

Lemma oa_exact_mean_shift : forall n score v mu, (0 < n)%nat ->
  oa_exact_mean n score v = oa_mass n score v mu / oa_mass n score (fun _ => 1) mu.
Proof.
  intros n score v mu N; unfold oa_exact_mean.
  rewrite <- (oa_mass_shift n score v 0 mu), <- (oa_mass_shift n score (fun _ => 1) 0 mu).
  pose proof (oa_mass_den_pos n score 0 N) as P.
  pose proof (exp_pos (0 - mu)) as E.
  field; lra.
Qed.

Lemma oa_exact_mean_probabilities : forall n score v,
  oa_exact_mean n score v = policy_sum n (fun j => row_exact n score j * v j).
Proof.
  intros n score v; unfold oa_exact_mean, oa_mass, row_exact.
  assert (D : policy_sum n (fun j => exp (fp32_word_real (score j) - 0) * 1) =
    policy_sum n (fun j => exp (fp32_word_real (score j)))).
  { apply policy_sum_ext; intros j _; rewrite Rminus_0_r; ring. }
  rewrite D; unfold Rdiv; rewrite Rmult_comm, <- policy_sum_scale.
  apply policy_sum_ext; intros j _; rewrite Rminus_0_r; ring.
Qed.

Lemma oa_causal_mass_prefix : forall kv_len live score v mu,
  (live <= kv_len)%nat ->
  oa_causal_mass kv_len live score v mu = oa_mass live score v mu.
Proof.
  intros kv_len live score v mu Le; unfold oa_causal_mass, oa_mass.
  replace kv_len with (live + (kv_len - live))%nat by lia.
  rewrite policy_sum_add_range.
  assert (Head : policy_sum live (fun j => oa_causal_weight live score mu j * v j) =
    policy_sum live (fun j => exp (fp32_word_real (score j) - mu) * v j)).
  { apply policy_sum_ext; intros j J; unfold oa_causal_weight.
    rewrite (proj2 (Nat.ltb_lt j live) J); reflexivity. }
  assert (Tail : policy_sum (kv_len - live) (fun j => oa_causal_weight live score mu (live + j)%nat * v (live + j)%nat) = 0).
  { rewrite (policy_sum_ext _ _ (fun _ => 0)).
    - rewrite policy_sum_const; ring.
    - intros j _; unfold oa_causal_weight.
      rewrite (proj2 (Nat.ltb_ge (live + j) live) ltac:(lia)); ring. }
  rewrite Head, Tail; ring.
Qed.

Theorem oa_exact_mean_causal_prefix : forall kv_len live score v,
  (live <= kv_len)%nat ->
  oa_causal_exact_mean kv_len live score v = oa_exact_mean live score v.
Proof.
  intros kv_len live score v Le; unfold oa_causal_exact_mean, oa_exact_mean.
  rewrite !oa_causal_mass_prefix by exact Le; reflexivity.
Qed.

(** ** Growth, floor, and load budgets *)
Definition oa_growth (eps : R) (tiles keys : nat) : R :=
  (1 + eps) ^ tiles * (1 + fp32_u) ^ (tiles + keys).

Definition oa_abs_growth (eps : R) (tiles keys : nat) : R :=
  (1 + eps + exp_sub_abs eps) ^ tiles * (1 + fp32_u) ^ (tiles + keys).

Definition oa_floor (eps radius : R) (tiles keys : nat) : R :=
  oa_abs_growth eps tiles keys *
    (INR tiles * INR keys * (exp_sub_abs eps * radius) + INR (tiles + keys) * policy_tiny).

Definition oa_online_load (eps : R) (tiles keys : nat) : R :=
  INR tiles * (eps + exp_sub_abs eps) + INR (tiles + keys) * fp32_u +
  INR tiles * INR keys * exp_sub_abs eps + INR (tiles + keys) * policy_tiny.

Definition oa_online_relative (c : R) : R :=
  (1 + fp32_u) * (1 + c) / (1 - 2 * c) - 1.

Definition oa_three_stage_relative (eps : R) (n kappa : nat) : R :=
  let c := three_load eps n kappa in
  (1 + fp32_u) ^ n * (1 + row_relative eps c + INR n * row_absolute eps c) - 1.

Definition oa_three_stage_absolute (n : nat) : R :=
  INR n * (1 + fp32_u) ^ n * policy_tiny.

Lemma oa_growth_step : forall eps t n L,
  (1 + fp32_u) ^ (S L) * (1 + eps) * oa_growth eps t n = oa_growth eps (S t) (n + L).
Proof.
  intros eps t n L; unfold oa_growth.
  replace (S t + (n + L))%nat with (S L + (t + n))%nat by lia.
  rewrite !pow_add; cbn [pow]; ring.
Qed.

Lemma oa_abs_growth_step : forall eps t n L,
  oa_abs_growth eps (S t) (n + L) =
    (1 + fp32_u) ^ (S L) * (1 + eps + exp_sub_abs eps) * oa_abs_growth eps t n.
Proof.
  intros eps t n L; unfold oa_abs_growth.
  replace (S t + (n + L))%nat with (S L + (t + n))%nat by lia.
  rewrite !pow_add; cbn [pow]; ring.
Qed.

Lemma oa_growth_le_abs_growth : forall eps tiles keys,
  0 <= eps ->
  1 <= oa_growth eps tiles keys /\ oa_growth eps tiles keys <= oa_abs_growth eps tiles keys.
Proof.
  intros eps tiles keys Eps.
  pose proof rescaled_constants as [[U0 _] _].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (policy_pow_ge_one eps tiles Eps) as P1.
  pose proof (policy_pow_ge_one fp32_u (tiles + keys) ltac:(lra)) as P2.
  unfold oa_growth, oa_abs_growth; split; [nra |].
  apply Rmult_le_compat_r; [lra |].
  apply pow_incr; lra.
Qed.

Lemma oa_abs_growth_mono : forall eps t1 t2 k1 k2,
  0 <= eps -> (t1 <= t2)%nat -> (k1 <= k2)%nat ->
  oa_abs_growth eps t1 k1 <= oa_abs_growth eps t2 k2.
Proof.
  intros eps t1 t2 k1 k2 Eps Ht Hk.
  pose proof rescaled_constants as [[U0 _] _].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  unfold oa_abs_growth.
  replace (1 + eps + exp_sub_abs eps) with (1 + (eps + exp_sub_abs eps)) by ring.
  apply Rmult_le_compat.
  - pose proof (policy_pow_ge_one (eps + exp_sub_abs eps) t1 ltac:(lra)); lra.
  - pose proof (policy_pow_ge_one fp32_u (t1 + k1) ltac:(lra)); lra.
  - apply policy_pow_monotone; [lra | exact Ht].
  - apply policy_pow_monotone; [lra | lia].
Qed.

Lemma oa_floor_mono : forall eps radius t1 t2 k1 k2,
  0 <= eps -> 0 <= radius -> (t1 <= t2)%nat -> (k1 <= k2)%nat ->
  0 <= oa_floor eps radius t1 k1 /\ oa_floor eps radius t1 k1 <= oa_floor eps radius t2 k2.
Proof.
  intros eps radius t1 t2 k1 k2 Eps Rad Ht Hk.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (oa_growth_le_abs_growth eps t1 k1 Eps) as [G1 GA1].
  pose proof (oa_abs_growth_mono eps t1 t2 k1 k2 Eps Ht Hk) as GM.
  pose proof (pos_INR t1); pose proof (pos_INR k1); pose proof (pos_INR (t1 + k1)).
  assert (ET0 : 0 <= exp_sub_abs eps * radius) by (apply Rmult_le_pos; lra).
  assert (TK1 : 0 <= INR t1 * INR k1) by (apply Rmult_le_pos; lra).
  assert (I1 : 0 <= INR t1 * INR k1 * (exp_sub_abs eps * radius) + INR (t1 + k1) * policy_tiny).
  { assert (0 <= INR t1 * INR k1 * (exp_sub_abs eps * radius)) by (apply Rmult_le_pos; lra).
    assert (0 <= INR (t1 + k1) * policy_tiny) by (apply Rmult_le_pos; lra).
    lra. }
  unfold oa_floor; split; [apply Rmult_le_pos; lra |].
  apply Rmult_le_compat; [lra | exact I1 | exact GM |].
  assert (Tle : INR t1 <= INR t2) by (apply le_INR; exact Ht).
  assert (Kle : INR k1 <= INR k2) by (apply le_INR; exact Hk).
  assert (S1 : INR t1 * INR k1 <= INR t2 * INR k2) by (apply Rmult_le_compat; lra).
  assert (S2 : INR (t1 + k1) <= INR (t2 + k2)) by (apply le_INR; lia).
  assert (S3 : INR t1 * INR k1 * (exp_sub_abs eps * radius) <= INR t2 * INR k2 * (exp_sub_abs eps * radius))
    by (apply Rmult_le_compat_r; lra).
  assert (S4 : INR (t1 + k1) * policy_tiny <= INR (t2 + k2) * policy_tiny)
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

Lemma oa_online_load_nonneg : forall eps tiles keys,
  0 <= eps -> 0 <= oa_online_load eps tiles keys.
Proof.
  intros eps tiles keys Eps.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (pos_INR tiles); pose proof (pos_INR keys); pose proof (pos_INR (tiles + keys)).
  unfold oa_online_load.
  assert (0 <= INR tiles * (eps + exp_sub_abs eps)) by (apply Rmult_le_pos; lra).
  assert (0 <= INR (tiles + keys) * fp32_u) by (apply Rmult_le_pos; lra).
  assert (0 <= INR tiles * INR keys) by (apply Rmult_le_pos; lra).
  assert (0 <= INR tiles * INR keys * exp_sub_abs eps) by (apply Rmult_le_pos; lra).
  assert (0 <= INR (tiles + keys) * policy_tiny) by (apply Rmult_le_pos; lra).
  lra.
Qed.

Lemma oa_online_load_mono : forall eps t1 t2 k1 k2,
  0 <= eps -> (t1 <= t2)%nat -> (k1 <= k2)%nat ->
  oa_online_load eps t1 k1 <= oa_online_load eps t2 k2.
Proof.
  intros eps t1 t2 k1 k2 Eps Ht Hk.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (pos_INR t1); pose proof (pos_INR k1).
  assert (Tle : INR t1 <= INR t2) by (apply le_INR; exact Ht).
  assert (Kle : INR k1 <= INR k2) by (apply le_INR; exact Hk).
  assert (Sle : INR (t1 + k1) <= INR (t2 + k2)) by (apply le_INR; lia).
  assert (P1 : INR t1 * INR k1 <= INR t2 * INR k2) by (apply Rmult_le_compat; lra).
  unfold oa_online_load.
  assert (H1 : INR t1 * (eps + exp_sub_abs eps) <= INR t2 * (eps + exp_sub_abs eps))
    by (apply Rmult_le_compat_r; lra).
  assert (H2 : INR (t1 + k1) * fp32_u <= INR (t2 + k2) * fp32_u)
    by (apply Rmult_le_compat_r; lra).
  assert (H3 : INR t1 * INR k1 * exp_sub_abs eps <= INR t2 * INR k2 * exp_sub_abs eps)
    by (apply Rmult_le_compat_r; lra).
  assert (H4 : INR (t1 + k1) * policy_tiny <= INR (t2 + k2) * policy_tiny)
    by (apply Rmult_le_compat_r; lra).
  lra.
Qed.

Lemma oa_online_relative_mono : forall c1 c2,
  0 <= c1 -> c1 <= c2 -> c2 < 1 / 2 ->
  oa_online_relative c1 <= oa_online_relative c2.
Proof.
  intros c1 c2 C1 Le C2.
  pose proof rescaled_constants as [[U0 _] _].
  unfold oa_online_relative.
  assert (H1 : (1 + fp32_u) * (1 + c1) <= (1 + fp32_u) * (1 + c2)) by nra.
  assert (H2 : / (1 - 2 * c1) <= / (1 - 2 * c2)) by (apply Rinv_le_contravar; lra).
  assert (H3 : 0 <= (1 + fp32_u) * (1 + c1)) by nra.
  assert (H4 : 0 <= / (1 - 2 * c1)) by (left; apply Rinv_0_lt_compat; lra).
  assert (H5 : (1 + fp32_u) * (1 + c1) / (1 - 2 * c1) <= (1 + fp32_u) * (1 + c2) / (1 - 2 * c2))
    by (unfold Rdiv; apply Rmult_le_compat; lra).
  lra.
Qed.

Lemma oa_load_abs_growth_bound : forall eps tiles keys,
  0 <= eps -> oa_online_load eps tiles keys <= 1 / 8 ->
  let a := INR tiles * (eps + exp_sub_abs eps) + INR (tiles + keys) * fp32_u in
  0 <= a <= oa_online_load eps tiles keys /\
  oa_abs_growth eps tiles keys <= / (1 - a) /\
  oa_abs_growth eps tiles keys <= 2.
Proof.
  intros eps tiles keys Eps Load a.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (pos_INR tiles); pose proof (pos_INR keys); pose proof (pos_INR (tiles + keys)).
  assert (A0 : 0 <= a).
  { unfold a; assert (0 <= INR tiles * (eps + exp_sub_abs eps)) by (apply Rmult_le_pos; lra);
    assert (0 <= INR (tiles + keys) * fp32_u) by (apply Rmult_le_pos; lra); lra. }
  assert (E0 : 0 <= INR tiles * INR keys * exp_sub_abs eps + INR (tiles + keys) * policy_tiny).
  { assert (0 <= INR tiles * INR keys) by (apply Rmult_le_pos; lra);
    assert (0 <= INR tiles * INR keys * exp_sub_abs eps) by (apply Rmult_le_pos; lra);
    assert (0 <= INR (tiles + keys) * policy_tiny) by (apply Rmult_le_pos; lra); lra. }
  assert (ALe : a <= oa_online_load eps tiles keys) by (unfold a, oa_online_load; lra).
  assert (Inv : oa_abs_growth eps tiles keys <= / (1 - a)).
  { unfold oa_abs_growth.
    replace (1 + eps + exp_sub_abs eps) with (1 + (eps + exp_sub_abs eps)) by ring.
    apply online_factor_upper; [lra | lra | unfold a in *; lra]. }
  assert (Two : / (1 - a) <= 2).
  { rewrite <- (Rinv_inv 2); apply Rinv_le_contravar; lra. }
  split; [lra | split; [exact Inv | lra]].
Qed.

Lemma oa_load_floor_bound : forall eps radius tiles keys,
  0 <= eps -> 1 <= radius -> oa_online_load eps tiles keys <= 1 / 8 ->
  let a := INR tiles * (eps + exp_sub_abs eps) + INR (tiles + keys) * fp32_u in
  let e := INR tiles * INR keys * exp_sub_abs eps + INR (tiles + keys) * policy_tiny in
  oa_floor eps radius tiles keys <= radius * e / (1 - a) /\
  oa_floor eps radius tiles keys <= radius.
Proof.
  intros eps radius tiles keys Eps Rad Load a e.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (exp_sub_abs_nonneg eps Eps) as Eta0.
  pose proof (pos_INR tiles) as T0; pose proof (pos_INR keys) as K0; pose proof (pos_INR (tiles + keys)) as TK0.
  destruct (oa_load_abs_growth_bound eps tiles keys Eps Load) as [[A0 ALe] [Inv Two]].
  cbv zeta in A0, ALe, Inv; fold a in A0, ALe, Inv.
  assert (E0 : 0 <= e).
  { unfold e; assert (0 <= INR tiles * INR keys) by (apply Rmult_le_pos; lra);
    assert (0 <= INR tiles * INR keys * exp_sub_abs eps) by (apply Rmult_le_pos; lra);
    assert (0 <= INR (tiles + keys) * policy_tiny) by (apply Rmult_le_pos; lra); lra. }
  assert (ELe : e <= oa_online_load eps tiles keys) by (unfold e, oa_online_load; unfold a in A0; lra).
  assert (InBound : INR tiles * INR keys * (exp_sub_abs eps * radius) + INR (tiles + keys) * policy_tiny <= radius * e).
  { unfold e; rewrite Rmult_plus_distr_l.
    assert (EQ1 : INR tiles * INR keys * (exp_sub_abs eps * radius) = radius * (INR tiles * INR keys * exp_sub_abs eps)) by ring.
    assert (EQ2 : INR (tiles + keys) * policy_tiny <= radius * (INR (tiles + keys) * policy_tiny)).
    { assert (0 <= INR (tiles + keys) * policy_tiny) by (apply Rmult_le_pos; lra); nra. }
    lra. }
  assert (In0 : 0 <= INR tiles * INR keys * (exp_sub_abs eps * radius) + INR (tiles + keys) * policy_tiny).
  { assert (0 <= INR tiles * INR keys) by (apply Rmult_le_pos; lra);
    assert (0 <= exp_sub_abs eps * radius) by (apply Rmult_le_pos; lra);
    assert (0 <= INR tiles * INR keys * (exp_sub_abs eps * radius)) by (apply Rmult_le_pos; lra);
    assert (0 <= INR (tiles + keys) * policy_tiny) by (apply Rmult_le_pos; lra); lra. }
  pose proof (oa_growth_le_abs_growth eps tiles keys Eps) as [G1 GA].
  assert (F1 : oa_floor eps radius tiles keys <= radius * e / (1 - a)).
  { unfold oa_floor, Rdiv.
    rewrite Rmult_comm with (r1 := radius * e).
    apply Rmult_le_compat; [lra | exact In0 | exact Inv | exact InBound]. }
  assert (F2 : radius * e / (1 - a) <= radius).
  { apply row_div_le; [lra |].
    assert (e <= 1 - a) by lra; nra. }
  split; [exact F1 | lra].
Qed.

(** ** Exact running maximum across tiles *)
Theorem oa_max_exact : forall width score tiles,
  (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) ->
  row_finite (oa_count width tiles) score ->
  forall t, (1 <= t <= tiles)%nat ->
  policy_finite (oa_max width score t) /\
  (forall j, (j < oa_count width t)%nat -> fp32_word_real (score j) <= fp32_word_real (oa_max width score t)) /\
  (exists j, (j < oa_count width t)%nat /\ fp32_word_real (score j) = fp32_word_real (oa_max width score t)).
Proof.
  intros width score tiles TPos WPos Fin t [T1 TLe].
  induction t as [|t IH]; [lia |].
  destruct t as [|t'].
  - cbn [oa_max oa_count]; rewrite Nat.add_0_l.
    pose proof (WPos 0%nat ltac:(lia)) as W0.
    assert (LaneFin : forall j, (j < width 0%nat)%nat -> policy_finite (score (oa_key width 0%nat j))).
    { intros j J; apply Fin; unfold oa_key; cbn [oa_count].
      pose proof (oa_count_mono width 1 tiles TLe) as CM; cbn [oa_count] in CM; lia. }
    destruct (policy_max_fold_negative_infinity (width 0%nat) (fun j => score (oa_key width 0%nat j)) W0 LaneFin)
      as [MF [Upper [j0 [J0 Att]]]].
    split; [exact MF | split].
    + intros j J; replace j with (oa_key width 0%nat j) by (unfold oa_key; cbn; lia); apply Upper; exact J.
    + exists j0; split; [exact J0 |].
      replace j0 with (oa_key width 0%nat j0) at 1 by (unfold oa_key; cbn; lia); symmetry; exact Att.
  - destruct (IH ltac:(lia) ltac:(lia)) as [PF [PUpper [j0 [J0 PAtt]]]].
    set (t := S t') in *.
    change (oa_max width score (S t))
      with (policy_max_fold (oa_max width score t) (width t) (fun j => score (oa_key width t j))).
    change (oa_count width (S t)) with (oa_count width t + width t)%nat.
    pose proof (oa_count_mono width (S t) tiles TLe) as CM;
      change (oa_count width (S t)) with (oa_count width t + width t)%nat in CM.
    assert (LaneFin : forall j, (j < width t)%nat -> policy_finite (score (oa_key width t j))).
    { intros j J; apply Fin; unfold oa_key; lia. }
    destruct (policy_max_fold_finite (width t) (oa_max width score t) (fun j => score (oa_key width t j)) PF LaneFin)
      as [MF [Grow [NewUpper Att]]].
    split; [exact MF | split].
    + intros j J; destruct (lt_dec j (oa_count width t)) as [Earlier | Current].
      * pose proof (PUpper j Earlier); lra.
      * replace j with (oa_key width t (j - oa_count width t)%nat) by (unfold oa_key; lia).
        apply NewUpper; lia.
    + destruct Att as [Same | [j1 [J1 Same]]].
      * exists j0; split; [lia | lra].
      * exists (oa_key width t j1); split; [unfold oa_key; lia | symmetry; exact Same].
Qed.

Lemma oa_max_monotone : forall width score tiles t,
  (1 <= t)%nat -> (t < tiles)%nat ->
  (forall r, (r < tiles)%nat -> (0 < width r)%nat) ->
  row_finite (oa_count width tiles) score ->
  fp32_word_real (oa_max width score t) <= fp32_word_real (oa_max width score (S t)).
Proof.
  intros width score tiles t T1 Tlt WPos Fin.
  destruct (oa_max_exact width score tiles ltac:(lia) WPos Fin t ltac:(lia)) as [PF _].
  cbn [oa_max].
  pose proof (oa_count_mono width (S t) tiles ltac:(lia)) as CM; cbn [oa_count] in CM.
  destruct (policy_max_fold_finite (width t) (oa_max width score t) (fun j => score (oa_key width t j)) PF
    ltac:(intros j J; apply Fin; unfold oa_key; lia)) as [_ [Grow _]].
  exact Grow.
Qed.

(** ** Inductive tile invariant for [oa_num_run] *)
Theorem oa_run_invariant : forall E eps width score value tiles radius,
  softmax_exp_contract E eps ->
  (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) ->
  let N := oa_count width tiles in
  1 <= radius ->
  oa_online_load eps tiles N <= 1 / 8 ->
  8 * INR N * radius <= policy_overflow ->
  row_finite N score ->
  (forall j, (j < N)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius) ->
  forall t, (t <= tiles)%nat ->
  signed_rescaled_word
    (oa_num_run E width score value t)
    (oa_mass (oa_count width t) score (fun j => fp32_word_real (value j)) (fp32_word_real (oa_max width score t)))
    (oa_mass (oa_count width t) score (fun j => Rabs (fp32_word_real (value j))) (fp32_word_real (oa_max width score t)))
    (oa_growth eps t (oa_count width t))
    (oa_floor eps radius t (oa_count width t)).
Proof.
  intros E eps width score value tiles radius Contract TPos WPos N Rad Load Room ScoreFin ValFin.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] [Floor0 _]]].
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  pose proof (exp_sub_abs_nonneg eps Eps0) as Eta0.
  pose proof (exp_sub_abs_bound eps (conj Eps0 Eps1)) as EtaBound.
  assert (EtaSmall : exp_sub_abs eps <= 1 / 1000) by lra.
  pose proof (oa_count_pos width tiles TPos WPos) as NPos.
  assert (N1 : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; unfold N; lia).
  destruct (oa_load_abs_growth_bound eps tiles N Eps0 Load) as [_ [_ AG2]].
  destruct (oa_load_floor_bound eps radius tiles N Eps0 Rad Load) as [_ FloorRad].
  induction t as [|t IH]; intros TLe.
  - unfold oa_num_run, oa_count, oa_mass, oa_growth, oa_floor, oa_abs_growth.
    cbn [policy_sum pow INR Nat.add].
    eapply signed_rescaled_weaken; [exact signed_rescaled_zero | lra | lra].
  - destruct t as [|t'].
    + (* First tile: [m_0 = -inf], [acc_0 = 0], rescale is [0 * 0 = 0]. *)
      cbn [oa_num_run]; unfold oa_tile_fma.
      set (m1 := oa_max width score 1%nat).
      set (L0 := width 0%nat).
      pose proof (oa_count_mono width 1 tiles TLe) as C1; cbn [oa_count] in C1; rewrite Nat.add_0_l in C1.
      destruct (oa_max_exact width score tiles TPos WPos ScoreFin 1%nat ltac:(lia)) as [M1Fin [M1Up _]].
      fold m1 in M1Fin, M1Up; cbn [oa_count] in M1Up; rewrite Nat.add_0_l in M1Up.
      change (oa_max width score 0%nat) with policy_negative_infinity.
      unfold oa_rescale; rewrite (signed_online_rescale_from_neg_inf E eps m1 Contract M1Fin).
      change (policy_multiply 0%Z 0%Z) with 0%Z.
      set (mu1 := fp32_word_real m1) in *.
      assert (Init0 : signed_rescaled_word 0%Z 0 0 ((1 + fp32_u) * (1 + eps)) 0).
      { eapply signed_rescaled_weaken; [exact signed_rescaled_zero | nra | lra]. }
      assert (Terms0 : forall l, (l < L0)%nat ->
        policy_finite (oa_term E (score (oa_key width 0%nat l)) m1) /\
        0 <= fp32_word_real (oa_term E (score (oa_key width 0%nat l)) m1) /\
        0 <= exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) /\
        Rabs (fp32_word_real (oa_term E (score (oa_key width 0%nat l)) m1) -
              exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1))
          <= eps * exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) + exp_sub_abs eps /\
        policy_finite (value (oa_key width 0%nat l)) /\
        Rabs (fp32_word_real (value (oa_key width 0%nat l))) <= radius).
      { intros l Hl; unfold oa_key; cbn [oa_count]; rewrite Nat.add_0_l.
        assert (HlN : (l < N)%nat) by (unfold N; lia).
        pose proof (ScoreFin l HlN) as SlFin.
        destruct (ValFin l HlN) as [VlFin VlRad].
        unfold oa_term; rewrite signed_online_term_finite by exact SlFin.
        destruct (contract_subtract_exp_signed_err E eps (score l) m1 Contract SlFin M1Fin (M1Up l Hl))
          as [EFin [ENonneg EErr]].
        fold mu1 in EErr.
        split; [exact EFin | split; [exact ENonneg | split; [left; apply exp_pos | split; [exact EErr | split; assumption]]]]. }
      assert (K1 : (1 + fp32_u) ^ L0 * ((1 + fp32_u) * (1 + eps)) = oa_growth eps 1%nat L0).
      { unfold oa_growth; cbn [pow Nat.add]; ring. }
      assert (B1Le : (1 + fp32_u) ^ L0 * (0 + INR L0 * (exp_sub_abs eps * radius + policy_tiny))
        <= oa_floor eps radius 1%nat L0).
      { unfold oa_floor, oa_abs_growth.
        rewrite Rplus_0_l; cbn [pow Nat.add].
        pose proof (pos_INR L0).
        pose proof (policy_pow_ge_one fp32_u L0 ltac:(lra)) as PL.
        assert (P_up : (1 + fp32_u) ^ L0 <= (1 + eps + exp_sub_abs eps) * 1 * ((1 + fp32_u) * (1 + fp32_u) ^ L0)).
        { assert (1 <= (1 + eps + exp_sub_abs eps) * (1 + fp32_u)) by nra; nra. }
        assert (I_up : INR L0 * (exp_sub_abs eps * radius + policy_tiny) <=
          1 * INR L0 * (exp_sub_abs eps * radius) + INR (S L0) * policy_tiny).
        { rewrite S_INR; nra. }
        assert (I_0 : 0 <= INR L0 * (exp_sub_abs eps * radius + policy_tiny)).
        { assert (0 <= exp_sub_abs eps * radius) by (apply Rmult_le_pos; lra); apply Rmult_le_pos; lra. }
        replace (INR 1) with 1 by reflexivity.
        apply Rmult_le_compat; lra. }
      assert (Mass1 : policy_sum L0 (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) *
        Rabs (fp32_word_real (value (oa_key width 0%nat l)))) <= INR N * radius).
      { eapply Rle_trans.
        - apply policy_sum_bounded with (c := radius); intros l Hl.
          unfold oa_key; cbn [oa_count]; rewrite Nat.add_0_l.
          assert (E1 : exp (fp32_word_real (score l) - mu1) <= 1)
            by (rewrite <- exp_0; apply policy_exp_monotone; pose proof (M1Up l Hl); lra).
          destruct (ValFin l ltac:(unfold N; lia)) as [_ Vr].
          pose proof (exp_pos (fp32_word_real (score l) - mu1)); pose proof (Rabs_pos (fp32_word_real (value l))); nra.
        - apply Rmult_le_compat_r; [lra | apply le_INR; exact C1]. }
      assert (Room1 :
        (1 + fp32_u) ^ L0 * ((1 + fp32_u) * (1 + eps)) *
          (0 + policy_sum L0 (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) *
                                       Rabs (fp32_word_real (value (oa_key width 0%nat l))))) +
        (1 + fp32_u) ^ L0 * (0 + INR L0 * (exp_sub_abs eps * radius + policy_tiny)) +
        exp_sub_abs eps * radius <= policy_overflow).
      { rewrite K1, Rplus_0_l.
        pose proof (oa_growth_le_abs_growth eps 1%nat L0 Eps0) as [G1 GA1].
        pose proof (oa_abs_growth_mono eps 1%nat tiles L0 N Eps0 TLe C1) as GM1.
        pose proof (oa_floor_mono eps radius 1%nat tiles L0 N Eps0 ltac:(lra) TLe C1) as [_ FM1].
        assert (H1 : oa_growth eps 1%nat L0 *
          policy_sum L0 (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) *
                                  Rabs (fp32_word_real (value (oa_key width 0%nat l)))) <= 2 * (INR N * radius)).
        { apply Rmult_le_compat; [lra | | lra | exact Mass1].
          apply policy_sum_nonneg; intros l _; pose proof (exp_pos (fp32_word_real (score (oa_key width 0%nat l)) - mu1));
          pose proof (Rabs_pos (fp32_word_real (value (oa_key width 0%nat l)))); nra. }
        assert (H2 : exp_sub_abs eps * radius <= radius) by nra.
        assert (H3 : radius <= INR N * radius) by nra.
        lra. }
      pose proof (signed_rescaled_fma_fold L0 0%Z 0 0 ((1 + fp32_u) * (1 + eps)) 0
        (fun l => oa_term E (score (oa_key width 0%nat l)) m1)
        (fun l => value (oa_key width 0%nat l))
        (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1))
        eps (exp_sub_abs eps) radius Init0 ltac:(nra) ltac:(lra) Eps0 Eta0 ltac:(lra) Terms0 Room1) as Folded.
      cbn [oa_count]; rewrite Nat.add_0_l; fold L0 m1 mu1.
      assert (XEq : 0 + policy_sum L0 (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) *
        fp32_word_real (value (oa_key width 0%nat l))) = oa_mass L0 score (fun j => fp32_word_real (value j)) mu1).
      { rewrite Rplus_0_l; unfold oa_mass; apply policy_sum_ext; intros l _; unfold oa_key; cbn; reflexivity. }
      assert (MEq : 0 + policy_sum L0 (fun l => exp (fp32_word_real (score (oa_key width 0%nat l)) - mu1) *
        Rabs (fp32_word_real (value (oa_key width 0%nat l)))) = oa_mass L0 score (fun j => Rabs (fp32_word_real (value j))) mu1).
      { rewrite Rplus_0_l; unfold oa_mass; apply policy_sum_ext; intros l _; unfold oa_key; cbn; reflexivity. }
      cbn beta in Folded; rewrite XEq, MEq, K1 in Folded.
      eapply signed_rescaled_weaken; [exact Folded | lra | exact B1Le].
    + (* Subsequent tiles [t = S t' >= 1]: apply [signed_rescaled_tile_fma_fold]. *)
      set (t := S t') in *.
      pose proof (IH ltac:(lia)) as Prev.
      change (oa_num_run E width score value (S t))
        with (oa_tile_fma E width score value t (oa_num_run E width score value t) (width t)).
      unfold oa_tile_fma.
      set (n := oa_count width t) in *.
      set (L := width t) in *.
      set (m := oa_max width score t) in *.
      set (m' := oa_max width score (S t)) in *.
      set (mu := fp32_word_real m) in *.
      set (nu := fp32_word_real m') in *.
      pose proof (oa_count_mono width (S t) tiles TLe) as CSN;
        change (oa_count width (S t)) with (oa_count width t + width t)%nat in CSN; fold n L in CSN.
      destruct (oa_max_exact width score tiles TPos WPos ScoreFin t ltac:(unfold t; lia)) as [MFin [MUp _]].
      destruct (oa_max_exact width score tiles TPos WPos ScoreFin (S t) ltac:(unfold t; lia)) as [M'Fin [M'Up _]].
      fold n m mu in MFin, MUp;
        change (oa_count width (S t)) with (oa_count width t + width t)%nat in M'Up; fold n L m' nu in M'Fin, M'Up.
      pose proof (oa_max_monotone width score tiles t ltac:(unfold t; lia) ltac:(lia) WPos ScoreFin) as Ord.
      fold m m' mu nu in Ord.
      destruct (signed_online_rescale_err E eps m m' Contract MFin M'Fin Ord) as [FFin [FNonneg FErr]].
      fold (oa_rescale E m m') mu nu in FFin, FNonneg, FErr.
      assert (ExpF : 0 <= exp (mu - nu) <= 1)
        by (split; [left; apply exp_pos | rewrite <- exp_0; apply policy_exp_monotone; lra]).
      assert (Terms : forall l, (l < L)%nat ->
        policy_finite (oa_term E (score (oa_key width t l)) m') /\
        0 <= fp32_word_real (oa_term E (score (oa_key width t l)) m') /\
        0 <= exp (fp32_word_real (score (oa_key width t l)) - nu) /\
        Rabs (fp32_word_real (oa_term E (score (oa_key width t l)) m') -
              exp (fp32_word_real (score (oa_key width t l)) - nu))
          <= eps * exp (fp32_word_real (score (oa_key width t l)) - nu) + exp_sub_abs eps /\
        policy_finite (value (oa_key width t l)) /\
        Rabs (fp32_word_real (value (oa_key width t l))) <= radius).
      { intros l Hl.
        assert (Idx : (oa_key width t l < n + L)%nat) by (unfold oa_key; fold n; lia).
        assert (IdxN : (oa_key width t l < N)%nat) by (unfold N; lia).
        pose proof (ScoreFin _ IdxN) as SlFin.
        destruct (ValFin _ IdxN) as [VlFin VlRad].
        unfold oa_term; rewrite signed_online_term_finite by exact SlFin.
        destruct (contract_subtract_exp_signed_err E eps (score (oa_key width t l)) m'
          Contract SlFin M'Fin (M'Up _ Idx)) as [EFin [ENonneg EErr]].
        fold nu in EErr.
        split; [exact EFin | split; [exact ENonneg | split; [left; apply exp_pos | split; [exact EErr | split; assumption]]]]. }
      pose proof (oa_growth_le_abs_growth eps t n Eps0) as [K1 KLeAG].
      pose proof (oa_abs_growth_mono eps t tiles n N Eps0 ltac:(lia) ltac:(lia)) as AGtLe.
      pose proof (oa_floor_mono eps radius t tiles n N Eps0 ltac:(lra) ltac:(lia) ltac:(lia)) as [Bt0 BtLe].
      assert (MassPrev : oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu <= INR n * radius).
      { apply oa_mass_abs_bound; [lra | intros j Hj; split; [apply MUp; exact Hj | apply ValFin; unfold N; lia]]. }
      assert (MassPrev0 : 0 <= oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu)
        by (eapply signed_rescaled_mass_nonneg; exact Prev).
      pose proof (oa_growth_step eps t n L) as KNext.
      assert (BNext :
        (1 + fp32_u) ^ L *
          (signed_rescale_floor (oa_growth eps t n)
             (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu)
             (oa_floor eps radius t n) eps (exp_sub_abs eps) +
           INR L * (exp_sub_abs eps * radius + policy_tiny))
        <= oa_floor eps radius (S t) (n + L)).
      { set (eta := exp_sub_abs eps) in *.
        set (Gnext := oa_abs_growth eps (S t) (n + L)).
        pose proof (oa_abs_growth_step eps t n L) as GStep; fold eta Gnext in GStep.
        assert (PowL_le_G : (1 + fp32_u) ^ L <= Gnext).
        { unfold Gnext, oa_abs_growth; fold eta.
          pose proof (policy_pow_ge_one (eps + eta) (S t) ltac:(lra)) as P1.
          replace (1 + (eps + eta)) with (1 + eps + eta) in P1 by ring.
          pose proof (policy_pow_monotone fp32_u L (S t + (n + L)) ltac:(lra) ltac:(lia)) as P2.
          pose proof (policy_pow_ge_one fp32_u L ltac:(lra)); nra. }
        pose proof (policy_pow_ge_one fp32_u L ltac:(lra)) as PL1.
        assert (H1 : (1 + fp32_u) ^ L * ((1 + fp32_u) * ((1 + eps + eta) * oa_floor eps radius t n)) =
          Gnext * (INR t * INR n * (eta * radius) + INR (t + n) * policy_tiny)).
        { unfold oa_floor; fold eta; rewrite GStep; cbn [pow]; ring. }
        assert (H2 : (1 + fp32_u) ^ L * ((1 + fp32_u) * (oa_growth eps t n *
            oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu * eta))
          <= Gnext * (INR n * (eta * radius))).
        { rewrite GStep; cbn [pow].
          assert (M1 : oa_growth eps t n * oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu
            <= oa_abs_growth eps t n * (INR n * radius))
            by (apply Rmult_le_compat; [lra | exact MassPrev0 | exact KLeAG | exact MassPrev]).
          assert (M2 : oa_growth eps t n * oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu * eta
            <= oa_abs_growth eps t n * (INR n * radius) * eta) by (apply Rmult_le_compat_r; lra).
          assert (M3 : oa_abs_growth eps t n * (INR n * radius) * eta
            <= (1 + eps + eta) * oa_abs_growth eps t n * (INR n * (eta * radius))).
          { assert (0 <= oa_abs_growth eps t n * (INR n * (eta * radius))).
            { pose proof (pos_INR n); assert (0 <= eta * radius) by (apply Rmult_le_pos; lra);
              assert (0 <= INR n * (eta * radius)) by (apply Rmult_le_pos; lra); apply Rmult_le_pos; lra. }
            replace (oa_abs_growth eps t n * (INR n * radius) * eta)
              with (oa_abs_growth eps t n * (INR n * (eta * radius))) by ring; nra. }
          assert (Ppos : 0 <= (1 + fp32_u) ^ L * (1 + fp32_u)) by nra.
          replace ((1 + fp32_u) * (1 + fp32_u) ^ L * (1 + eps + eta) * oa_abs_growth eps t n * (INR n * (eta * radius)))
            with ((1 + fp32_u) ^ L * (1 + fp32_u) * ((1 + eps + eta) * oa_abs_growth eps t n * (INR n * (eta * radius)))) by ring.
          rewrite <- Rmult_assoc; apply Rmult_le_compat_l; [exact Ppos | lra]. }
        assert (H3 : (1 + fp32_u) ^ L * (policy_tiny + INR L * (eta * radius + policy_tiny))
          <= Gnext * (INR L * (eta * radius) + (1 + INR L) * policy_tiny)).
        { replace (policy_tiny + INR L * (eta * radius + policy_tiny))
            with (INR L * (eta * radius) + (1 + INR L) * policy_tiny) by ring.
          apply Rmult_le_compat_r; [| exact PowL_le_G].
          pose proof (pos_INR L); assert (0 <= eta * radius) by (apply Rmult_le_pos; lra);
          assert (0 <= INR L * (eta * radius)) by (apply Rmult_le_pos; lra); nra. }
        assert (Split :
          (1 + fp32_u) ^ L *
            (signed_rescale_floor (oa_growth eps t n)
               (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu)
               (oa_floor eps radius t n) eps eta +
             INR L * (eta * radius + policy_tiny)) =
          (1 + fp32_u) ^ L * ((1 + fp32_u) * ((1 + eps + eta) * oa_floor eps radius t n)) +
          (1 + fp32_u) ^ L * ((1 + fp32_u) * (oa_growth eps t n *
            oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu * eta)) +
          (1 + fp32_u) ^ L * (policy_tiny + INR L * (eta * radius + policy_tiny)))
          by (unfold signed_rescale_floor; ring).
        rewrite Split.
        change (oa_floor eps radius (S t) (n + L))
          with (Gnext * (INR (S t) * INR (n + L) * (eta * radius) + INR (S t + (n + L)) * policy_tiny)).
        assert (GnextPos : 0 <= Gnext) by (pose proof (oa_growth_le_abs_growth eps (S t) (n + L) Eps0); unfold Gnext; lra).
        assert (Coeff :
          (INR t * INR n * (eta * radius) + INR (t + n) * policy_tiny) +
          INR n * (eta * radius) +
          (INR L * (eta * radius) + (1 + INR L) * policy_tiny)
          <= INR (S t) * INR (n + L) * (eta * radius) + INR (S t + (n + L)) * policy_tiny).
        { rewrite !plus_INR, (S_INR t).
          pose proof (pos_INR t); pose proof (pos_INR L).
          assert (0 <= eta * radius) by (apply Rmult_le_pos; lra).
          assert (0 <= INR t * INR L) by (apply Rmult_le_pos; lra).
          assert (0 <= INR t * INR L * (eta * radius)) by (apply Rmult_le_pos; lra).
          lra. }
        assert (Final : Gnext * ((INR t * INR n * (eta * radius) + INR (t + n) * policy_tiny) +
          INR n * (eta * radius) + (INR L * (eta * radius) + (1 + INR L) * policy_tiny))
          <= Gnext * (INR (S t) * INR (n + L) * (eta * radius) + INR (S t + (n + L)) * policy_tiny))
          by (apply Rmult_le_compat_l; [exact GnextPos | exact Coeff]).
        rewrite !Rmult_plus_distr_l in Final; lra. }
      assert (XEq :
        oa_mass n score (fun j => fp32_word_real (value j)) mu * exp (mu - nu) +
        policy_sum L (fun l => exp (fp32_word_real (score (oa_key width t l)) - nu) *
                               fp32_word_real (value (oa_key width t l))) =
        oa_mass (n + L) score (fun j => fp32_word_real (value j)) nu).
      { rewrite oa_mass_shift; unfold oa_mass; rewrite policy_sum_add_range; reflexivity. }
      assert (MEq :
        oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu * exp (mu - nu) +
        policy_sum L (fun l => exp (fp32_word_real (score (oa_key width t l)) - nu) *
                               Rabs (fp32_word_real (value (oa_key width t l)))) =
        oa_mass (n + L) score (fun j => Rabs (fp32_word_real (value j))) nu).
      { rewrite oa_mass_shift; unfold oa_mass; rewrite policy_sum_add_range; reflexivity. }
      assert (MassNext : oa_mass (n + L) score (fun j => Rabs (fp32_word_real (value j))) nu <= INR N * radius).
      { apply Rle_trans with (INR (n + L) * radius).
        - apply oa_mass_abs_bound; [lra | intros j Hj; split; [apply M'Up; exact Hj | apply ValFin; unfold N; lia]].
        - apply Rmult_le_compat_r; [lra | apply le_INR; exact CSN]. }
      assert (MulRoom : (oa_growth eps t n * oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu +
        oa_floor eps radius t n) * (1 + eps + exp_sub_abs eps) <= policy_overflow).
      { assert (H1 : oa_growth eps t n * oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu
          <= 2 * (INR N * radius)).
        { assert (INR n <= INR N) by (apply le_INR; lia).
          assert (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu <= INR N * radius)
            by (eapply Rle_trans; [exact MassPrev | apply Rmult_le_compat_r; lra]).
          apply Rmult_le_compat; lra. }
        assert (H2 : oa_floor eps radius t n <= INR N * radius) by nra.
        assert (H3 : (oa_growth eps t n * oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu +
          oa_floor eps radius t n) * (1 + eps + exp_sub_abs eps) <= (3 * (INR N * radius)) * 2).
        { apply Rmult_le_compat; [nra | lra | lra | lra]. }
        lra. }
      assert (FoldRoom :
        (1 + fp32_u) ^ (S L) * (1 + eps) * oa_growth eps t n *
          (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu * exp (mu - nu) +
           policy_sum L (fun l => exp (fp32_word_real (score (oa_key width t l)) - nu) *
                                  Rabs (fp32_word_real (value (oa_key width t l))))) +
        (1 + fp32_u) ^ L *
          (signed_rescale_floor (oa_growth eps t n)
             (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu)
             (oa_floor eps radius t n) eps (exp_sub_abs eps) +
           INR L * (exp_sub_abs eps * radius + policy_tiny)) +
        exp_sub_abs eps * radius <= policy_overflow).
      { rewrite KNext, MEq.
        pose proof (oa_growth_le_abs_growth eps (S t) (n + L) Eps0) as [G1' GA1'].
        pose proof (oa_abs_growth_mono eps (S t) tiles (n + L) N Eps0 TLe CSN) as GM'.
        pose proof (oa_floor_mono eps radius (S t) tiles (n + L) N Eps0 ltac:(lra) TLe CSN) as [_ FM'].
        assert (MassNext0 : 0 <= oa_mass (n + L) score (fun j => Rabs (fp32_word_real (value j))) nu).
        { unfold oa_mass; apply policy_sum_nonneg; intros j _.
          pose proof (exp_pos (fp32_word_real (score j) - nu)); pose proof (Rabs_pos (fp32_word_real (value j))); nra. }
        assert (H1 : oa_growth eps (S t) (n + L) * oa_mass (n + L) score (fun j => Rabs (fp32_word_real (value j))) nu
          <= 2 * (INR N * radius)) by (apply Rmult_le_compat; lra).
        assert (H2 : exp_sub_abs eps * radius <= INR N * radius) by nra.
        assert (H3 : radius <= INR N * radius) by nra.
        lra. }
      pose proof (signed_rescaled_tile_fma_fold L (oa_num_run E width score value t)
        (oa_mass n score (fun j => fp32_word_real (value j)) mu)
        (oa_mass n score (fun j => Rabs (fp32_word_real (value j))) mu)
        (oa_growth eps t n) (oa_floor eps radius t n)
        (oa_rescale E m m') (exp (mu - nu))
        (fun l => oa_term E (score (oa_key width t l)) m')
        (fun l => value (oa_key width t l))
        (fun l => exp (fp32_word_real (score (oa_key width t l)) - nu))
        eps (exp_sub_abs eps) radius
        Prev K1 Bt0 Eps0 Eta0 ltac:(lra) FFin FNonneg ExpF FErr Terms MulRoom FoldRoom) as Step.
      change (oa_count width (S t)) with (oa_count width t + width t)%nat; fold n L m' nu.
      cbn beta in Step; rewrite XEq, MEq, KNext in Step.
      eapply signed_rescaled_weaken; [exact Step | lra | exact BNext].
Qed.

(** ** Online attention row bound against the exact real mean *)
Theorem oa_row_bound : forall E eps width score value tiles radius,
  softmax_exp_contract E eps ->
  (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) ->
  let N := oa_count width tiles in
  1 <= radius ->
  oa_online_load eps tiles N <= 1 / 8 ->
  8 * INR N * radius <= policy_overflow ->
  row_finite N score ->
  (forall j, (j < N)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius) ->
  policy_finite (oa_output E width score value tiles) /\
  Rabs (fp32_word_real (oa_output E width score value tiles) -
        oa_exact_mean N score (fun j => fp32_word_real (value j)))
    <= oa_online_relative (oa_online_load eps tiles N) * radius + policy_tiny.
Proof.
  intros E eps width score value tiles radius Contract TPos WPos N Rad Load Room ScoreFin ValFin.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  pose proof (oa_count_pos width tiles TPos WPos) as NPos; fold N in NPos.
  assert (N1 : 1 <= INR N) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact NPos).
  set (mu := fp32_word_real (oa_max width score tiles)).
  pose proof (oa_run_invariant E eps width score value tiles radius
    Contract TPos WPos Rad Load Room ScoreFin ValFin tiles (le_n tiles)) as Num.
  fold N mu in Num.
  destruct policy_one_finite as [OneFin OneVal].
  assert (DenRoom : 8 * INR N * 1 <= policy_overflow) by nra.
  assert (OneVals : forall j, (j < N)%nat -> policy_finite policy_one /\ Rabs (fp32_word_real policy_one) <= 1).
  { intros j _; rewrite OneVal, Rabs_R1; split; [exact OneFin | lra]. }
  pose proof (oa_run_invariant E eps width score (fun _ => policy_one) tiles 1
    Contract TPos WPos ltac:(lra) Load DenRoom ScoreFin OneVals tiles (le_n tiles)) as Den.
  fold N mu in Den; fold (oa_den_run E width score tiles) in Den; cbn beta in Den.
  assert (DenXEq : oa_mass N score (fun _ => fp32_word_real policy_one) mu = oa_mass N score (fun _ => 1) mu)
    by (unfold oa_mass; apply policy_sum_ext; intros; rewrite OneVal; reflexivity).
  assert (DenMEq : oa_mass N score (fun _ => Rabs (fp32_word_real policy_one)) mu = oa_mass N score (fun _ => 1) mu)
    by (unfold oa_mass; apply policy_sum_ext; intros; rewrite OneVal, Rabs_R1; reflexivity).
  rewrite DenXEq, DenMEq in Den.
  destruct (oa_max_exact width score tiles TPos WPos ScoreFin tiles ltac:(lia)) as [_ [_ [j0 [J0 Att]]]].
  fold N mu in J0, Att.
  set (X := oa_mass N score (fun j => fp32_word_real (value j)) mu) in *.
  set (A := oa_mass N score (fun j => Rabs (fp32_word_real (value j))) mu) in *.
  set (D := oa_mass N score (fun _ => 1) mu) in *.
  assert (D1 : 1 <= D).
  { unfold D, oa_mass.
    replace 1 with (exp (fp32_word_real (score j0) - mu) * 1) at 1
      by (rewrite Att, Rminus_diag, exp_0; ring).
    apply (policy_sum_term N (fun j => exp (fp32_word_real (score j) - mu) * 1) j0 J0).
    intros j _; pose proof (exp_pos (fp32_word_real (score j) - mu)); lra. }
  assert (AD : A <= radius * D).
  { unfold A, D, oa_mass; rewrite <- policy_sum_scale; apply policy_sum_le; intros j Hj.
    destruct (ValFin j Hj) as [_ Vr]; pose proof (exp_pos (fp32_word_real (score j) - mu)); nra. }
  set (k := oa_growth eps tiles N) in *.
  set (b_n := oa_floor eps radius tiles N) in *.
  set (b_d := oa_floor eps 1 tiles N) in *.
  pose proof (oa_growth_le_abs_growth eps tiles N Eps0) as [K1 KLeAG]; fold k in K1, KLeAG.
  pose proof (oa_floor_mono eps radius tiles tiles N N Eps0 ltac:(lra) (le_n tiles) (le_n N)) as [Bn0 _]; fold b_n in Bn0.
  pose proof (oa_floor_mono eps 1 tiles tiles N N Eps0 ltac:(lra) (le_n tiles) (le_n N)) as [Bd0 _]; fold b_d in Bd0.
  set (c := oa_online_load eps tiles N) in *.
  set (a := INR tiles * (eps + exp_sub_abs eps) + INR (tiles + N) * fp32_u).
  set (e := INR tiles * INR N * exp_sub_abs eps + INR (tiles + N) * policy_tiny).
  assert (CSplit : c = a + e) by (unfold c, a, e, oa_online_load; ring).
  destruct (oa_load_abs_growth_bound eps tiles N Eps0 Load) as [[A0 ALe] [AGInv AG2]]; cbv zeta in A0, ALe, AGInv; fold a c in A0, ALe, AGInv.
  destruct (oa_load_floor_bound eps radius tiles N Eps0 Rad Load) as [BnInv BnRad]; cbv zeta in BnInv; fold a e b_n in BnInv, BnRad.
  destruct (oa_load_floor_bound eps 1 tiles N Eps0 ltac:(lra) Load) as [BdInv BdOne]; cbv zeta in BdInv; fold a e b_d in BdInv, BdOne.
  assert (E0 : 0 <= e) by (pose proof (oa_online_load_nonneg eps tiles N Eps0); lra).
  set (delta_d := (k - 1) + b_d).
  assert (DeltaBound : delta_d <= c / (1 - a)).
  { unfold delta_d.
    assert (KSub : k - 1 <= a / (1 - a)).
    { replace (a / (1 - a)) with (/ (1 - a) - 1) by (field; lra); lra. }
    assert (BdBound : b_d <= e / (1 - a)) by (rewrite Rmult_1_l in BdInv; exact BdInv).
    replace (c / (1 - a)) with (a / (1 - a) + e / (1 - a)) by (rewrite CSplit; field; lra).
    lra. }
  assert (OneMinusDelta : (1 - 2 * c) / (1 - a) <= 1 - delta_d).
  { assert (Eq : 1 - c / (1 - a) = (1 - a - c) / (1 - a)) by (field; lra).
    assert (Le : (1 - 2 * c) / (1 - a) <= (1 - a - c) / (1 - a))
      by (unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | lra]).
    lra. }
  assert (DeltaLt : delta_d < 1).
  { assert (H1 : 0 < (1 - 2 * c) / (1 - a)) by (unfold Rdiv; apply Rmult_lt_0_compat; [lra | apply Rinv_0_lt_compat; lra]).
    lra. }
  assert (NormRoom : (k * radius + b_n) / (1 - delta_d) <= policy_overflow).
  { assert (H1 : 1 - 2 * c >= 3 / 4) by lra.
    assert (H2 : 3 / 4 <= 1 - delta_d).
    { eapply Rle_trans; [| exact OneMinusDelta].
      apply row_le_div; lra. }
    assert (H3 : k * radius + b_n <= 3 * radius) by nra.
    assert (H4 : (k * radius + b_n) / (1 - delta_d) <= 4 * radius).
    { apply row_div_le; [lra | nra]. }
    assert (H5 : 4 * radius <= 8 * INR N * radius) by nra.
    lra. }
  destruct (signed_rescaled_normalize_split _ _ X A D k b_n k b_d radius
    Num Den D1 ltac:(lra) AD K1 Bn0 K1 Bd0 DeltaLt NormRoom) as [OutFin OutErr].
  cbv zeta in OutErr; fold delta_d in OutErr.
  unfold oa_output; split; [exact OutFin |].
  rewrite (oa_exact_mean_shift N score _ mu NPos); fold X D.
  assert (ADr : A / D <= radius) by (apply row_div_le; lra).
  assert (KDiv : k / (1 - delta_d) <= / (1 - 2 * c)).
  { apply row_div_le; [lra |].
    apply Rle_trans with (/ (1 - a)); [lra |].
    apply Rle_trans with (/ (1 - 2 * c) * ((1 - 2 * c) / (1 - a))).
    - right; field; split; lra.
    - apply Rmult_le_compat_l; [left; apply Rinv_0_lt_compat; lra | exact OneMinusDelta]. }
  assert (BnDiv : b_n / (1 - delta_d) <= radius * c / (1 - 2 * c)).
  { apply row_div_le; [lra |].
    apply Rle_trans with (radius * e / (1 - a)); [exact BnInv |].
    apply Rle_trans with (radius * c / (1 - a)).
    - unfold Rdiv; apply Rmult_le_compat_r; [left; apply Rinv_0_lt_compat; lra | nra].
    - apply Rle_trans with ((radius * c / (1 - 2 * c)) * ((1 - 2 * c) / (1 - a))).
      + right; field; split; lra.
      + apply Rmult_le_compat_l; [| exact OneMinusDelta].
        unfold Rdiv; apply Rmult_le_pos; [pose proof (oa_online_load_nonneg eps tiles N Eps0); nra | left; apply Rinv_0_lt_compat; lra]. }
  assert (Coeff0 : 0 <= (1 + fp32_u) * k / (1 - delta_d) - 1).
  { assert (1 - delta_d <= (1 + fp32_u) * k) by (unfold delta_d; nra).
    assert (1 <= (1 + fp32_u) * k / (1 - delta_d)) by (apply row_le_div; lra); lra. }
  assert (Term1 : ((1 + fp32_u) * k / (1 - delta_d) - 1) * (A / D)
    <= ((1 + fp32_u) / (1 - 2 * c) - 1) * radius).
  { apply Rle_trans with (((1 + fp32_u) * k / (1 - delta_d) - 1) * radius);
      [apply Rmult_le_compat_l; lra |].
    apply Rmult_le_compat_r; [lra |].
    replace ((1 + fp32_u) * k / (1 - delta_d)) with ((1 + fp32_u) * (k / (1 - delta_d))) by (unfold Rdiv; ring).
    replace ((1 + fp32_u) / (1 - 2 * c)) with ((1 + fp32_u) * / (1 - 2 * c)) by (unfold Rdiv; ring).
    assert ((1 + fp32_u) * (k / (1 - delta_d)) <= (1 + fp32_u) * / (1 - 2 * c))
      by (apply Rmult_le_compat_l; lra).
    lra. }
  assert (Term2 : (1 + fp32_u) * b_n / (1 - delta_d)
    <= (1 + fp32_u) * (radius * c / (1 - 2 * c))).
  { replace ((1 + fp32_u) * b_n / (1 - delta_d)) with ((1 + fp32_u) * (b_n / (1 - delta_d))) by (unfold Rdiv; ring).
    apply Rmult_le_compat_l; lra. }
  assert (Combine :
    ((1 + fp32_u) / (1 - 2 * c) - 1) * radius + (1 + fp32_u) * (radius * c / (1 - 2 * c)) =
    oa_online_relative c * radius) by (unfold oa_online_relative; field; lra).
  lra.
Qed.

(** ** Three-stage reference bound under any declared exponential *)
Lemma oa_three_load_mono : forall eps n1 n2 kappa,
  (n1 <= n2)%nat -> three_load eps n1 kappa <= three_load eps n2 kappa.
Proof.
  intros eps n1 n2 kappa Le; unfold three_load.
  pose proof rescaled_constants as [[U0 _] _].
  assert (H : INR (Nat.pred n1) <= INR (Nat.pred n2)) by (apply le_INR; lia).
  nra.
Qed.

Lemma oa_three_stage_relative_mono : forall eps n1 n2 kappa,
  0 <= eps <= 1 / 1000 -> (n1 <= n2)%nat -> three_load eps n2 kappa <= 1 / 4 ->
  oa_three_stage_relative eps n1 kappa <= oa_three_stage_relative eps n2 kappa.
Proof.
  intros eps n1 n2 kappa Eps Le Load2.
  pose proof rescaled_constants as [[U0 U1] _].
  pose proof (oa_three_load_mono eps n1 n2 kappa Le) as CLe.
  unfold oa_three_stage_relative.
  set (c1 := three_load eps n1 kappa) in *.
  set (c2 := three_load eps n2 kappa) in *.
  assert (C1Pos : 0 <= c1).
  { unfold c1, three_load, row_sum_tiny.
    pose proof (pos_INR (Nat.pred n1)); pose proof (pos_INR kappa); nra. }
  assert (RR : row_relative eps c1 <= row_relative eps c2 /\ row_absolute eps c1 <= row_absolute eps c2).
  { unfold row_relative, row_absolute.
    assert (I : / (1 - c1) <= / (1 - c2)) by (apply Rinv_le_contravar; lra).
    assert (P0 : 0 <= (1 + fp32_u) ^ 2 * (1 + eps)) by (cbn [pow]; nra).
    assert (Q : (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c1) <= (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c2))
      by (unfold Rdiv; apply Rmult_le_compat_l; lra).
    assert (D0 : 0 <= fp32_u / ((1 - fp32_u) * (27182 / 10000)))
      by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]).
    split; [lra | apply Rplus_le_compat_r, Rmult_le_compat_r; lra]. }
  assert (RR1Pos : 0 <= row_relative eps c1).
  { unfold row_relative; assert (1 <= (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c1))
      by (apply row_le_div; [lra | cbn [pow]; nra]); lra. }
  assert (RA1Pos : 0 <= row_absolute eps c1).
  { unfold row_absolute.
    assert (0 <= (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c1))
      by (unfold Rdiv; apply Rmult_le_pos; [cbn [pow]; nra | left; apply Rinv_0_lt_compat; lra]).
    assert (0 <= fp32_u / ((1 - fp32_u) * (27182 / 10000)))
      by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; nra]).
    nra. }
  pose proof (policy_pow_ge_one fp32_u n1 ltac:(lra)).
  pose proof (policy_pow_monotone fp32_u n1 n2 ltac:(lra) Le).
  pose proof (pos_INR n1); assert (NLe : INR n1 <= INR n2) by (apply le_INR; exact Le).
  assert (NRA : INR n1 * row_absolute eps c1 <= INR n2 * row_absolute eps c2)
    by (apply Rmult_le_compat; lra).
  assert (Inner0 : 0 <= 1 + row_relative eps c1 + INR n1 * row_absolute eps c1) by nra.
  assert (Prod : (1 + fp32_u) ^ n1 * (1 + row_relative eps c1 + INR n1 * row_absolute eps c1)
    <= (1 + fp32_u) ^ n2 * (1 + row_relative eps c2 + INR n2 * row_absolute eps c2))
    by (apply Rmult_le_compat; lra).
  lra.
Qed.

Lemma oa_three_stage_absolute_mono : forall n1 n2,
  (n1 <= n2)%nat -> oa_three_stage_absolute n1 <= oa_three_stage_absolute n2.
Proof.
  intros n1 n2 Le; unfold oa_three_stage_absolute.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  pose proof (pos_INR n1); pose proof (policy_pow_ge_one fp32_u n1 ltac:(lra)).
  apply Rmult_le_compat_r; [lra | apply Rmult_le_compat; [lra | lra | apply le_INR; exact Le | apply policy_pow_monotone; [lra | exact Le]]].
Qed.

Theorem oa_three_stage_bound : forall E eps n kappa score value radius,
  softmax_exp_contract E eps ->
  (0 < n)%nat ->
  INR n <= exp (INR kappa) ->
  three_load eps n kappa <= 1 / 4 ->
  1 <= radius ->
  8 * INR n * radius <= policy_overflow ->
  row_finite n score ->
  (forall j, (j < n)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius) ->
  policy_finite (oa_three_stage_reference E n score value) /\
  Rabs (fp32_word_real (oa_three_stage_reference E n score value) -
        oa_exact_mean n score (fun j => fp32_word_real (value j)))
    <= oa_three_stage_relative eps n kappa * radius + oa_three_stage_absolute n.
Proof.
  intros E eps n kappa score value radius Contract NPos Width Load Rad Room ScoreFin ValFin.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  set (prob := three_output E n score).
  set (p := row_exact n score).
  set (c := three_load eps n kappa) in *.
  set (rr := row_relative eps c).
  set (ar := row_absolute eps c).
  assert (Prob : forall j, (j < n)%nat ->
    policy_finite (prob j) /\ Rabs (fp32_word_real (prob j) - p j) <= rr * p j + ar).
  { intros j Hj; exact (three_softmax_bound E eps n kappa score j Contract NPos Width Load ScoreFin Hj). }
  assert (PPos : forall j, 0 <= p j)
    by (intros j; left; exact (policy_softmax_positive n (fun i => fp32_word_real (score i)) j NPos)).
  assert (PSum : policy_sum n p = 1)
    by (exact (policy_softmax_sum n (fun i => fp32_word_real (score i)) NPos)).
  assert (Nu : INR n * fp32_u <= 1 / 2).
  { unfold c, three_load, row_sum_tiny in Load.
    destruct n as [|m]; [lia |]; cbn [Nat.pred] in *; rewrite S_INR.
    pose proof (pos_INR kappa).
    assert (0 <= fp32_u * INR kappa) by nra.
    lra. }
  assert (G2 : 1 <= (1 + fp32_u) ^ n <= 2).
  { split; [apply policy_pow_ge_one; lra | apply online_pow_two; exact Nu]. }
  assert (NCap : INR n <= 4194305).
  { unfold c, three_load, row_sum_tiny in Load.
    destruct n as [|m]; [lia |]; cbn [Nat.pred] in *; rewrite S_INR.
    pose proof (pos_INR kappa); assert (0 <= fp32_u * INR kappa) by nra.
    rewrite fp32_u_value in *; lra. }
  assert (C0 : 0 <= c).
  { unfold c, three_load, row_sum_tiny; pose proof (pos_INR (Nat.pred n)); pose proof (pos_INR kappa); nra. }
  assert (RR_bound : 0 <= rr <= 1 / 2).
  { unfold rr, row_relative.
    assert (Inv : 1 <= / (1 - c) <= 4 / 3) by (split; [rewrite <- Rinv_1; apply Rinv_le_contravar; lra | rewrite <- (Rinv_inv (4/3)); apply Rinv_le_contravar; lra]).
    assert (P : 1 <= (1 + fp32_u) ^ 2 * (1 + eps) <= 101 / 100) by (rewrite fp32_u_value; cbn [pow]; nra).
    unfold Rdiv; split; nra. }
  assert (AR_bound : 0 <= ar <= 1 / 10000000).
  { unfold ar, row_absolute.
    assert (Inv : 1 <= / (1 - c) <= 4 / 3) by (split; [rewrite <- Rinv_1; apply Rinv_le_contravar; lra | rewrite <- (Rinv_inv (4/3)); apply Rinv_le_contravar; lra]).
    assert (P : 1 <= (1 + fp32_u) ^ 2 * (1 + eps) <= 101 / 100) by (rewrite fp32_u_value; cbn [pow]; nra).
    assert (Q : 0 <= (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c) <= 2) by (unfold Rdiv; nra).
    rewrite fp32_u_value; split; nra. }
  assert (Norm : policy_product_abs prob value n <= radius * (1 + rr + INR n * ar)).
  { unfold policy_product_abs.
    apply Rle_trans with (policy_sum n (fun j => radius * ((1 + rr) * p j + ar))).
    - apply policy_sum_le; intros j Hj.
      destruct (Prob j Hj) as [_ B]; destruct (ValFin j Hj) as [_ Hv].
      rewrite Rabs_mult.
      pose proof (Rabs_triang (p j) (fp32_word_real (prob j) - p j)) as Sz.
      replace (p j + (fp32_word_real (prob j) - p j)) with (fp32_word_real (prob j)) in Sz by ring.
      rewrite (Rabs_pos_eq (p j)) in Sz by apply PPos.
      eapply Rle_trans with (((1 + rr) * p j + ar) * radius).
      + apply Rmult_le_compat; try apply Rabs_pos; lra.
      + right; ring.
    - rewrite policy_sum_scale, policy_sum_plus, policy_sum_scale, policy_sum_const, PSum; lra. }
  assert (Pert : Rabs (policy_product_sum prob value n -
      policy_sum n (fun j => p j * fp32_word_real (value j))) <= radius * (rr + INR n * ar)).
  { unfold policy_product_sum; rewrite <- policy_softmax_sum_minus.
    apply Rle_trans with (policy_sum n (fun j => radius * (rr * p j + ar))).
    - apply policy_sum_abs_le; intros j Hj.
      replace (fp32_word_real (prob j) * fp32_word_real (value j) - p j * fp32_word_real (value j))
        with ((fp32_word_real (prob j) - p j) * fp32_word_real (value j)) by ring.
      rewrite Rabs_mult; destruct (ValFin j Hj) as [_ Hv]; destruct (Prob j Hj) as [_ B].
      rewrite Rmult_comm with (r1 := radius); apply Rmult_le_compat; try apply Rabs_pos; assumption.
    - rewrite policy_sum_scale, policy_sum_plus, policy_sum_scale, policy_sum_const, PSum; lra. }
  assert (FmaRoom : (1 + fp32_u) ^ n * policy_product_abs prob value n +
      (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny <= policy_overflow).
  { assert (Factor : 1 + rr + INR n * ar <= 2).
    { pose proof (pos_INR n); assert (INR n * ar <= 4194305 * (1 / 10000000)) by (apply Rmult_le_compat; lra); lra. }
    assert (AbsPos : 0 <= policy_product_abs prob value n)
      by (unfold policy_product_abs; apply policy_sum_nonneg; intros; apply Rabs_pos).
    assert (H1 : (1 + fp32_u) ^ n * policy_product_abs prob value n <= 2 * (2 * radius))
      by (apply Rmult_le_compat; [lra | exact AbsPos | lra | eapply Rle_trans; [exact Norm | nra]]).
    assert (H2 : (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny <= 1).
    { pose proof (pos_INR n); rewrite policy_tiny_value.
      assert ((INR n + 1) * (1 + fp32_u) ^ n <= 4194306 * 2) by (apply Rmult_le_compat; lra); lra. }
    assert (N1 : 1 <= INR n) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact NPos).
    nra. }
  destruct (policy_fma_chain_error prob value n
    ltac:(intros j Hj; split; [apply Prob | apply ValFin]; exact Hj) FmaRoom) as [OutFin OutErr].
  unfold oa_three_stage_reference; fold prob; split; [exact OutFin |].
  rewrite oa_exact_mean_probabilities; fold p.
  set (a := fp32_word_real (policy_fma_chain prob value n)) in *.
  set (b := policy_product_sum prob value n) in *.
  set (y := policy_sum n (fun j => p j * fp32_word_real (value j))) in *.
  replace (a - y) with ((a - b) + (b - y)) by ring.
  eapply Rle_trans; [apply Rabs_triang |].
  assert (H1 : ((1 + fp32_u) ^ n - 1) * policy_product_abs prob value n
    <= ((1 + fp32_u) ^ n - 1) * (radius * (1 + rr + INR n * ar)))
    by (apply Rmult_le_compat_l; lra).
  unfold oa_three_stage_relative, oa_three_stage_absolute; fold c rr ar.
  assert (Combine :
    ((1 + fp32_u) ^ n - 1) * (radius * (1 + rr + INR n * ar)) + radius * (rr + INR n * ar) =
    ((1 + fp32_u) ^ n * (1 + rr + INR n * ar) - 1) * radius) by ring.
  lra.
Qed.

(** ** Triangle-inequality refinement between tiled online and 3-stage attention *)
Theorem oa_vs_three_stage : forall E eps width score value tiles kappa radius,
  softmax_exp_contract E eps ->
  (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) ->
  let N := oa_count width tiles in
  INR N <= exp (INR kappa) ->
  1 <= radius ->
  oa_online_load eps tiles N <= 1 / 8 ->
  three_load eps N kappa <= 1 / 4 ->
  8 * INR N * radius <= policy_overflow ->
  row_finite N score ->
  (forall j, (j < N)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius) ->
  let online := oa_output E width score value tiles in
  let staged := oa_three_stage_reference E N score value in
  let exact := oa_exact_mean N score (fun j => fp32_word_real (value j)) in
  let ro := oa_online_relative (oa_online_load eps tiles N) in
  let rr := oa_three_stage_relative eps N kappa in
  let ar := oa_three_stage_absolute N in
  policy_finite online /\ policy_finite staged /\
  Rabs (fp32_word_real online - exact) <= ro * radius + policy_tiny /\
  Rabs (fp32_word_real staged - exact) <= rr * radius + ar /\
  Rabs (fp32_word_real online - fp32_word_real staged) <= (ro + rr) * radius + (policy_tiny + ar).
Proof.
  intros E eps width score value tiles kappa radius Contract TPos WPos N Width Rad Load RefLoad Room ScoreFin ValFin
    online staged exact ro rr ar.
  pose proof (oa_count_pos width tiles TPos WPos) as NPos; fold N in NPos.
  destruct (oa_row_bound E eps width score value tiles radius Contract TPos WPos Rad Load Room ScoreFin ValFin)
    as [OFin OErr].
  fold N online exact ro in OFin, OErr.
  destruct (oa_three_stage_bound E eps N kappa score value radius Contract NPos Width RefLoad Rad Room ScoreFin ValFin)
    as [SFin SErr].
  fold staged exact rr ar in SFin, SErr.
  split; [exact OFin | split; [exact SFin | split; [exact OErr | split; [exact SErr |]]]].
  replace (fp32_word_real online - fp32_word_real staged)
    with ((fp32_word_real online - exact) - (fp32_word_real staged - exact)) by ring.
  assert (Tri : Rabs ((fp32_word_real online - exact) - (fp32_word_real staged - exact))
    <= Rabs (fp32_word_real online - exact) + Rabs (fp32_word_real staged - exact)).
  { unfold Rminus at 1; eapply Rle_trans; [apply Rabs_triang | rewrite Rabs_Ropp; lra]. }
  lra.
Qed.

(** ** Causal prefix refinement *)
Theorem oa_causal_prefix_refines : forall E eps kv_len live width score value tiles kappa radius,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat ->
  (0 < tiles)%nat ->
  (forall t, (t < tiles)%nat -> (0 < width t)%nat) ->
  oa_count width tiles = live ->
  INR kv_len <= exp (INR kappa) ->
  1 <= radius ->
  oa_online_load eps tiles live <= 1 / 8 ->
  three_load eps kv_len kappa <= 1 / 4 ->
  8 * INR kv_len * radius <= policy_overflow ->
  row_finite live score ->
  (forall j, (j < live)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius) ->
  let online := oa_output E width score value tiles in
  let staged := oa_three_stage_reference E live score value in
  let exact := oa_causal_exact_mean kv_len live score (fun j => fp32_word_real (value j)) in
  let ro := oa_online_relative (oa_online_load eps tiles live) in
  let rr := oa_three_stage_relative eps live kappa in
  let ar := oa_three_stage_absolute live in
  policy_finite online /\ policy_finite staged /\
  Rabs (fp32_word_real online - exact) <= ro * radius + policy_tiny /\
  Rabs (fp32_word_real staged - exact) <= rr * radius + ar /\
  Rabs (fp32_word_real online - fp32_word_real staged) <= (ro + rr) * radius + (policy_tiny + ar).
Proof.
  intros E eps kv_len live width score value tiles kappa radius Contract [LPos LLe] TPos WPos Count
    Width Rad Load RefLoad Room ScoreFin ValFin online staged exact ro rr ar.
  assert (LiveWidth : INR live <= exp (INR kappa))
    by (eapply Rle_trans; [apply le_INR; exact LLe | exact Width]).
  assert (LiveRefLoad : three_load eps live kappa <= 1 / 4)
    by (eapply Rle_trans; [apply oa_three_load_mono; exact LLe | exact RefLoad]).
  assert (LiveRoom : 8 * INR live * radius <= policy_overflow).
  { assert (H : INR live <= INR kv_len) by (apply le_INR; exact LLe); nra. }
  unfold exact; rewrite oa_exact_mean_causal_prefix by exact LLe.
  pose proof (oa_vs_three_stage E eps width score value tiles kappa radius
    Contract TPos WPos
    ltac:(rewrite Count; exact LiveWidth) Rad
    ltac:(rewrite Count; exact Load)
    ltac:(rewrite Count; exact LiveRefLoad)
    ltac:(rewrite Count; exact LiveRoom)
    ltac:(rewrite Count; exact ScoreFin)
    ltac:(rewrite Count; exact ValFin)) as Main.
  cbv zeta in Main; rewrite Count in Main; exact Main.
Qed.

(** ** Causal [-inf]-masked diagonal-tile and full-KV refinement *)
Lemma policy_max_fold_ext : forall acc n f g,
  (forall j, (j < n)%nat -> f j = g j) ->
  policy_max_fold acc n f = policy_max_fold acc n g.
Proof.
  intros acc n f g Ext; induction n as [|n IH]; cbn [policy_max_fold]; [reflexivity |].
  rewrite IH by (intros j Hj; apply Ext; lia); rewrite Ext by lia; reflexivity.
Qed.

Lemma policy_max_fold_add_range : forall acc a b f,
  policy_max_fold (policy_max_fold acc a f) b (fun j => f (a + j)%nat) =
  policy_max_fold acc (a + b) f.
Proof.
  intros acc a b f; induction b as [|b IH]; cbn [policy_max_fold].
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [policy_max_fold]; rewrite IH; reflexivity.
Qed.

Lemma policy_max_fold_neg_inf : forall acc n f,
  (policy_finite acc \/ acc = policy_negative_infinity) ->
  (forall j, (j < n)%nat -> f j = policy_negative_infinity) ->
  policy_max_fold acc n f = acc.
Proof.
  intros acc n f Hacc Hinf; induction n as [|n IH]; cbn [policy_max_fold]; [reflexivity |].
  rewrite IH by (intros j Hj; apply Hinf; lia); rewrite Hinf by lia.
  destruct Hacc as [Fin | ->].
  - exact (policy_max_step_neg_inf_right acc Fin).
  - exact policy_max_step_neg_inf_both.
Qed.

Lemma oa_max_flatten : forall width score t,
  oa_max width score t = three_maximum (oa_count width t) score.
Proof.
  intros width score t; induction t as [|t IH]; cbn [oa_max oa_count]; [reflexivity |].
  rewrite IH; unfold oa_key, three_maximum.
  exact (policy_max_fold_add_range policy_negative_infinity (oa_count width t) (width t) score).
Qed.

Lemma three_maximum_causal_masked : forall n live score,
  (0 < live <= n)%nat -> row_finite live score ->
  three_maximum n (oa_causal_mask_score live score) = three_maximum live score.
Proof.
  intros n live score [LPos LLe] Fin; unfold three_maximum.
  replace n with (live + (n - live))%nat by lia.
  rewrite <- policy_max_fold_add_range.
  assert (Head : policy_max_fold policy_negative_infinity live (oa_causal_mask_score live score) =
    policy_max_fold policy_negative_infinity live score).
  { apply policy_max_fold_ext; intros j Hj; unfold oa_causal_mask_score.
    rewrite (proj2 (Nat.ltb_lt j live) Hj); reflexivity. }
  rewrite Head.
  destruct (three_maximum_exact live score LPos Fin) as [MFin _].
  apply policy_max_fold_neg_inf; [left; exact MFin |].
  intros j _; unfold oa_causal_mask_score.
  rewrite (proj2 (Nat.ltb_ge (live + j) live) ltac:(lia)); reflexivity.
Qed.

Theorem oa_max_causal_masked : forall width live score t,
  (0 < live)%nat -> row_finite live score ->
  (live <= oa_count width t)%nat ->
  oa_max width (oa_causal_mask_score live score) t = three_maximum live score.
Proof.
  intros width live score t LPos Fin Ge.
  rewrite oa_max_flatten.
  exact (three_maximum_causal_masked (oa_count width t) live score (conj LPos Ge) Fin).
Qed.

Lemma oa_uniform_diag_geometry : forall kv_len live tile_kv,
  (0 < live <= kv_len)%nat -> (0 < tile_kv)%nat ->
  let tiles_diag := oa_tile_count live tile_kv in
  let tiles_full := oa_tile_count kv_len tile_kv in
  let d := Nat.pred tiles_diag in
  tiles_diag = S d /\
  (tiles_diag <= tiles_full)%nat /\
  (d * tile_kv < live)%nat /\
  (live <= tiles_diag * tile_kv)%nat /\
  (forall r, (r < d)%nat -> oa_tile_width kv_len tile_kv r = oa_tile_width live tile_kv r) /\
  (forall r, (r <= d)%nat ->
    oa_count (oa_tile_width kv_len tile_kv) r = oa_count (oa_tile_width live tile_kv) r /\
    (oa_count (oa_tile_width kv_len tile_kv) r < live)%nat) /\
  (oa_tile_width live tile_kv d <= oa_tile_width kv_len tile_kv d)%nat /\
  (oa_count (oa_tile_width kv_len tile_kv) d + oa_tile_width live tile_kv d = live)%nat /\
  (forall t, (tiles_diag <= t)%nat -> (live <= oa_count (oa_tile_width kv_len tile_kv) t)%nat).
Proof.
  intros kv_len live tile_kv [LPos LLe] TPos tiles_diag tiles_full d.
  pose proof (oa_tile_count_pos live tile_kv LPos TPos) as DPos; fold tiles_diag in DPos.
  assert (DEq : tiles_diag = S d) by (unfold d; lia).
  assert (TLe : (tiles_diag <= tiles_full)%nat)
    by (unfold tiles_diag, tiles_full; apply oa_tile_count_mono; lia).
  pose proof (Nat.div_mod (live + tile_kv - 1) tile_kv ltac:(lia)) as DM.
  pose proof (Nat.mod_upper_bound (live + tile_kv - 1) tile_kv ltac:(lia)) as Mod.
  change ((live + tile_kv - 1) / tile_kv)%nat with tiles_diag in DM.
  assert (DLt : (d * tile_kv < live)%nat) by nia.
  assert (DGe : (live <= tiles_diag * tile_kv)%nat) by nia.
  split; [exact DEq | split; [exact TLe | split; [exact DLt | split; [exact DGe | split; [| split; [| split; [| split]]]]]]].
  - intros r Hr; unfold oa_tile_width; nia.
  - intros r Hr; rewrite !oa_count_uniform_partial by exact TPos; split; nia.
  - unfold oa_tile_width; lia.
  - rewrite oa_count_uniform_partial by exact TPos; unfold oa_tile_width; nia.
  - intros t Ht; rewrite oa_count_uniform_partial by exact TPos; nia.
Qed.

Lemma oa_rescale_same : forall E m,
  policy_finite m -> oa_rescale E m m = policy_one.
Proof.
  intros E m MFin; unfold oa_rescale, signed_online_rescale.
  rewrite (proj2 (policy_less_equal_real m m MFin MFin) (Rle_refl _)); reflexivity.
Qed.

Lemma policy_fold_ext : forall f g acc n,
  (forall l a, (l < n)%nat -> f l a = g l a) ->
  policy_fold f acc n = policy_fold g acc n.
Proof.
  intros f g acc n Ext; induction n as [|n IH]; cbn [policy_fold]; [reflexivity |].
  rewrite IH by (intros l a Hl; apply Ext; lia); apply Ext; lia.
Qed.

Lemma policy_fold_add_range : forall step acc a b,
  policy_fold step acc (a + b) =
  policy_fold (fun j => step (a + j)%nat) (policy_fold step acc a) b.
Proof.
  intros step acc a b; induction b as [|b IH]; cbn [policy_fold].
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [policy_fold]; rewrite IH; reflexivity.
Qed.

Lemma policy_fold_masked_fma_noop : forall (w v : nat -> Z) acc n,
  policy_finite acc -> Rabs (fp32_word_real acc) <= policy_overflow ->
  (forall j, (j < n)%nat -> w j = 0%Z /\ policy_finite (v j)) ->
  policy_finite (policy_fold (fun j a => policy_fma (w j) (v j) a) acc n) /\
  fp32_word_real (policy_fold (fun j a => policy_fma (w j) (v j) a) acc n) = fp32_word_real acc.
Proof.
  intros w v acc n AFin ABound Lanes; induction n as [|n IH]; cbn [policy_fold].
  - split; [exact AFin | reflexivity].
  - destruct (IH (fun j Hj => Lanes j ltac:(lia))) as [PFin PVal].
    destruct (Lanes n ltac:(lia)) as [W0 VFin].
    rewrite W0.
    destruct (causal_masked_fma_noop (v n) _ VFin PFin ltac:(rewrite PVal; exact ABound)) as [NFin NVal].
    split; [exact NFin | rewrite NVal; exact PVal].
Qed.

Theorem oa_num_run_causal_masked_real : forall E eps kv_len live tile_kv score value radius t,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat -> (0 < tile_kv)%nat ->
  let tiles_diag := oa_tile_count live tile_kv in
  let tiles_full := oa_tile_count kv_len tile_kv in
  let width_live := oa_tile_width live tile_kv in
  let width_full := oa_tile_width kv_len tile_kv in
  1 <= radius ->
  oa_online_load eps tiles_diag live <= 1 / 8 ->
  8 * INR live * radius <= policy_overflow ->
  row_finite live score ->
  row_finite kv_len value ->
  (forall j, (j < live)%nat -> Rabs (fp32_word_real (value j)) <= radius) ->
  (tiles_diag <= t <= tiles_full)%nat ->
  policy_finite (oa_num_run E width_full (oa_causal_mask_score live score) value t) /\
  fp32_word_real (oa_num_run E width_full (oa_causal_mask_score live score) value t) =
    fp32_word_real (oa_num_run E width_live score value tiles_diag).
Proof.
  intros E eps kv_len live tile_kv score value radius t Contract [LPos LLe] TPos
    tiles_diag tiles_full width_live width_full Rad Load Room ScoreFin ValFin ValRad [TGe TLe].
  pose proof (contract_eps _ _ Contract) as [Eps0 _].
  set (ms := oa_causal_mask_score live score) in *.
  set (d := Nat.pred tiles_diag).
  destruct (oa_uniform_diag_geometry kv_len live tile_kv (conj LPos LLe) TPos)
    as [DEq [TDF [DLt [DGe [WPrefix [CPrefix [WDiagLe [DiagLive CountGe]]]]]]]].
  cbv zeta in DEq, TDF, DLt, DGe, WPrefix, CPrefix, WDiagLe, DiagLive, CountGe;
    fold tiles_diag tiles_full width_live width_full d in
      DEq, TDF, DLt, DGe, WPrefix, CPrefix, WDiagLe, DiagLive, CountGe.
  assert (CountLive : oa_count width_live tiles_diag = live)
    by (apply oa_count_uniform; lia).
  assert (CountFull : oa_count width_full tiles_full = kv_len)
    by (apply oa_count_uniform; lia).
  assert (MaxPrefix : forall r, (r <= d)%nat ->
    oa_max width_full ms r = oa_max width_live score r).
  { intros r Hr; rewrite !oa_max_flatten.
    destruct (CPrefix r Hr) as [CEq CLt]; rewrite CEq.
    unfold three_maximum; apply policy_max_fold_ext; intros j Hj.
    unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_lt j live) ltac:(lia)); reflexivity. }
  assert (RunPrefix : forall r, (r <= d)%nat ->
    oa_num_run E width_full ms value r = oa_num_run E width_live score value r).
  { induction r as [|r IH]; intros Hr; cbn [oa_num_run]; [reflexivity |].
    unfold oa_tile_fma; rewrite (IH ltac:(lia)), (WPrefix r ltac:(lia)),
      (MaxPrefix r ltac:(lia)), (MaxPrefix (S r) Hr).
    apply policy_fold_ext; intros l a Hl.
    destruct (CPrefix r ltac:(lia)) as [CEq _].
    destruct (CPrefix (S r) Hr) as [_ CLtS]; cbn [oa_count] in CLtS.
    unfold oa_key; rewrite CEq.
    assert (KeyLt : (oa_count width_live r + l < live)%nat)
      by (rewrite (WPrefix r ltac:(lia)) in CLtS; lia).
    unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_lt _ live) KeyLt); reflexivity. }
  assert (ValLive : forall j, (j < live)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius)
    by (intros j Hj; split; [apply ValFin; lia | apply ValRad; exact Hj]).
  assert (WLivePos : forall r, (r < tiles_diag)%nat -> (0 < width_live r)%nat)
    by (intros r Hr; apply oa_tile_width_pos; lia).
  pose proof (oa_run_invariant E eps width_live score value tiles_diag radius
    Contract ltac:(lia) WLivePos Rad
    ltac:(rewrite CountLive; exact Load)
    ltac:(rewrite CountLive; exact Room)
    ltac:(rewrite CountLive; exact ScoreFin)
    ltac:(rewrite CountLive; exact ValLive)
    tiles_diag (le_n tiles_diag)) as LiveInv.
  rewrite CountLive in LiveInv.
  set (acc_live := oa_num_run E width_live score value tiles_diag) in *.
  destruct (oa_max_exact width_live score tiles_diag ltac:(lia) WLivePos
    ltac:(rewrite CountLive; exact ScoreFin) tiles_diag ltac:(lia)) as [_ [MaxLiveUp _]].
  rewrite CountLive in MaxLiveUp.
  assert (AccLiveFin : policy_finite acc_live) by (destruct LiveInv as [F _]; exact F).
  assert (AccLiveBound : Rabs (fp32_word_real acc_live) <= policy_overflow).
  { pose proof (signed_rescaled_size _ _ _ _ _ LiveInv) as Sz.
    pose proof (oa_growth_le_abs_growth eps tiles_diag live Eps0) as [G1 GA].
    destruct (oa_load_abs_growth_bound eps tiles_diag live Eps0 Load) as [_ [_ AG2]].
    destruct (oa_load_floor_bound eps radius tiles_diag live Eps0 Rad Load) as [_ FloorRad].
    assert (MassB : oa_mass live score (fun j => Rabs (fp32_word_real (value j)))
      (fp32_word_real (oa_max width_live score tiles_diag)) <= INR live * radius).
    { apply oa_mass_abs_bound; [lra | intros j Hj; split; [apply MaxLiveUp; exact Hj | apply ValRad; exact Hj]]. }
    assert (Mass0 : 0 <= oa_mass live score (fun j => Rabs (fp32_word_real (value j)))
      (fp32_word_real (oa_max width_live score tiles_diag)))
      by (eapply signed_rescaled_mass_nonneg; exact LiveInv).
    assert (KMass : oa_growth eps tiles_diag live *
      oa_mass live score (fun j => Rabs (fp32_word_real (value j)))
        (fp32_word_real (oa_max width_live score tiles_diag)) <= 2 * (INR live * radius))
      by (apply Rmult_le_compat; lra).
    assert (L1 : 1 <= INR live) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact LPos).
    nra. }
  assert (MaxDiagEq : oa_max width_full ms tiles_diag = oa_max width_live score tiles_diag).
  { unfold ms; rewrite (oa_max_causal_masked width_full live score tiles_diag LPos ScoreFin (CountGe tiles_diag (le_n tiles_diag))).
    rewrite oa_max_flatten, CountLive; reflexivity. }
  assert (DiagEq :
    policy_finite (oa_num_run E width_full ms value tiles_diag) /\
    fp32_word_real (oa_num_run E width_full ms value tiles_diag) = fp32_word_real acc_live).
  { rewrite DEq; cbn [oa_num_run]; unfold oa_tile_fma.
    replace (width_full d) with (width_live d + (width_full d - width_live d))%nat by lia.
    rewrite policy_fold_add_range.
    assert (FirstPart :
      policy_fold (fun l a => policy_fma (oa_term E (ms (oa_key width_full d l)) (oa_max width_full ms (S d)))
                                         (value (oa_key width_full d l)) a)
        (policy_multiply (oa_num_run E width_full ms value d)
                         (oa_rescale E (oa_max width_full ms d) (oa_max width_full ms (S d))))
        (width_live d) = acc_live).
    { unfold acc_live; rewrite DEq; cbn [oa_num_run]; unfold oa_tile_fma.
      rewrite DEq in MaxDiagEq.
      rewrite (RunPrefix d (le_n d)), (MaxPrefix d (le_n d)), MaxDiagEq.
      apply policy_fold_ext; intros l a Hl.
      destruct (CPrefix d (le_n d)) as [CEq _].
      unfold oa_key; rewrite CEq.
      assert (KeyLt : (oa_count width_live d + l < live)%nat) by lia.
      unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_lt _ live) KeyLt); reflexivity. }
    rewrite FirstPart.
    apply (policy_fold_masked_fma_noop
      (fun j => oa_term E (ms (oa_key width_full d (width_live d + j)%nat)) (oa_max width_full ms (S d)))
      (fun j => value (oa_key width_full d (width_live d + j)%nat))
      acc_live (width_full d - width_live d) AccLiveFin AccLiveBound).
    intros j Hj.
    assert (KeyGe : (live <= oa_key width_full d (width_live d + j)%nat)%nat) by (unfold oa_key; lia).
    assert (KeyLtKV : (oa_key width_full d (width_live d + j)%nat < kv_len)%nat).
    { pose proof (oa_count_mono width_full (S d) tiles_full ltac:(lia)) as CM.
      cbn [oa_count] in CM; rewrite CountFull in CM; unfold oa_key; lia. }
    split.
    - unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_ge _ live) KeyGe).
      exact (oa_term_neg_inf E eps _ Contract).
    - apply ValFin; exact KeyLtKV. }
  assert (TailStep : forall r, (tiles_diag + r <= tiles_full)%nat ->
    policy_finite (oa_num_run E width_full ms value (tiles_diag + r)) /\
    fp32_word_real (oa_num_run E width_full ms value (tiles_diag + r)) = fp32_word_real acc_live).
  { induction r as [|r IH]; intros Hr.
    - rewrite Nat.add_0_r; exact DiagEq.
    - rewrite Nat.add_succ_r; set (u := (tiles_diag + r)%nat) in *.
      destruct (IH ltac:(lia)) as [UFin UVal].
      cbn [oa_num_run]; unfold oa_tile_fma.
      assert (MuEq : oa_max width_full ms u = three_maximum live score)
        by (apply oa_max_causal_masked; [exact LPos | exact ScoreFin | apply CountGe; unfold u; lia]).
      assert (MSuEq : oa_max width_full ms (S u) = three_maximum live score)
        by (apply oa_max_causal_masked; [exact LPos | exact ScoreFin | apply CountGe; unfold u; lia]).
      destruct (three_maximum_exact live score LPos ScoreFin) as [MFin _].
      rewrite MuEq, MSuEq, (oa_rescale_same E _ MFin).
      destruct (policy_multiply_one (oa_num_run E width_full ms value u) UFin
        ltac:(rewrite UVal; exact AccLiveBound)) as [MulFin MulVal].
      destruct (policy_fold_masked_fma_noop
        (fun l => oa_term E (ms (oa_key width_full u l)) (three_maximum live score))
        (fun l => value (oa_key width_full u l))
        (policy_multiply (oa_num_run E width_full ms value u) policy_one)
        (width_full u) MulFin ltac:(rewrite MulVal, UVal; exact AccLiveBound)) as [NFin NVal].
      + intros l Hl.
        pose proof (CountGe u ltac:(unfold u; lia)) as CGeU.
        pose proof (oa_count_mono width_full (S u) tiles_full ltac:(lia)) as CM.
        cbn [oa_count] in CM; rewrite CountFull in CM.
        assert (KeyGe : (live <= oa_key width_full u l)%nat) by (unfold oa_key; lia).
        assert (KeyLtKV : (oa_key width_full u l < kv_len)%nat) by (unfold oa_key; lia).
        split.
        * unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_ge _ live) KeyGe).
          exact (oa_term_neg_inf E eps _ Contract).
        * apply ValFin; exact KeyLtKV.
      + split; [exact NFin | rewrite NVal, MulVal, UVal; reflexivity]. }
  replace t with (tiles_diag + (t - tiles_diag))%nat by lia.
  apply TailStep; lia.
Qed.

Theorem oa_run_causal_masked_real : forall E eps kv_len live tile_kv score value radius t,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat -> (0 < tile_kv)%nat ->
  let tiles_diag := oa_tile_count live tile_kv in
  let tiles_full := oa_tile_count kv_len tile_kv in
  let width_live := oa_tile_width live tile_kv in
  let width_full := oa_tile_width kv_len tile_kv in
  1 <= radius ->
  oa_online_load eps tiles_diag live <= 1 / 8 ->
  8 * INR live * radius <= policy_overflow ->
  row_finite live score ->
  row_finite kv_len value ->
  (forall j, (j < live)%nat -> Rabs (fp32_word_real (value j)) <= radius) ->
  (tiles_diag <= t <= tiles_full)%nat ->
  policy_finite (oa_num_run E width_full (oa_causal_mask_score live score) value t) /\
  fp32_word_real (oa_num_run E width_full (oa_causal_mask_score live score) value t) =
    fp32_word_real (oa_num_run E width_live score value tiles_diag) /\
  policy_finite (oa_den_run E width_full (oa_causal_mask_score live score) t) /\
  fp32_word_real (oa_den_run E width_full (oa_causal_mask_score live score) t) =
    fp32_word_real (oa_den_run E width_live score tiles_diag).
Proof.
  intros E eps kv_len live tile_kv score value radius t Contract LiveRng TPos
    tiles_diag tiles_full width_live width_full Rad Load Room ScoreFin ValFin ValRad TRng.
  destruct (oa_num_run_causal_masked_real E eps kv_len live tile_kv score value radius t
    Contract LiveRng TPos Rad Load Room ScoreFin ValFin ValRad TRng) as [NFin NVal].
  destruct policy_one_finite as [OneFin OneVal].
  assert (L1 : 1 <= INR live) by (replace 1 with (INR 1) by reflexivity; apply le_INR; lia).
  assert (DenRoom : 8 * INR live * 1 <= policy_overflow) by nra.
  destruct (oa_num_run_causal_masked_real E eps kv_len live tile_kv score (fun _ => policy_one) 1 t
    Contract LiveRng TPos ltac:(lra) Load DenRoom ScoreFin
    (fun _ _ => OneFin) ltac:(intros j _; cbn beta; rewrite OneVal, Rabs_R1; lra) TRng) as [DFin DVal].
  exact (conj NFin (conj NVal (conj DFin DVal))).
Qed.

Lemma oa_divide_real_ext : forall n1 n2 d1 d2,
  policy_finite n1 -> policy_finite n2 -> fp32_word_real n2 = fp32_word_real n1 ->
  policy_finite d1 -> policy_finite d2 -> fp32_word_real d2 = fp32_word_real d1 ->
  fp32_word_real d1 <> 0 ->
  Rabs (fp32_word_real n1 / fp32_word_real d1) <= policy_overflow ->
  policy_finite (policy_divide n2 d2) /\
  fp32_word_real (policy_divide n2 d2) = fp32_word_real (policy_divide n1 d1).
Proof.
  intros n1 n2 d1 d2 N1 N2 En D1 D2 Ed Dnz Room.
  destruct (policy_divide_error n1 d1 N1 D1 Dnz Room) as [_ [V1 _]].
  destruct (policy_divide_error n2 d2 N2 D2 ltac:(lra) ltac:(rewrite En, Ed; exact Room)) as [F2 [V2 _]].
  split; [exact F2 | rewrite V1, V2, En, Ed; reflexivity].
Qed.

Theorem oa_causal_masked_output_bound : forall E eps kv_len live tile_kv score value radius t,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat -> (0 < tile_kv)%nat ->
  let tiles_diag := oa_tile_count live tile_kv in
  let tiles_full := oa_tile_count kv_len tile_kv in
  let width_live := oa_tile_width live tile_kv in
  let width_full := oa_tile_width kv_len tile_kv in
  1 <= radius ->
  oa_online_load eps tiles_diag live <= 1 / 8 ->
  8 * INR live * radius <= policy_overflow ->
  row_finite live score ->
  row_finite kv_len value ->
  (forall j, (j < live)%nat -> Rabs (fp32_word_real (value j)) <= radius) ->
  (tiles_diag <= t <= tiles_full)%nat ->
  let out_masked := oa_output E width_full (oa_causal_mask_score live score) value t in
  let out_live := oa_output E width_live score value tiles_diag in
  policy_finite out_masked /\
  fp32_word_real out_masked = fp32_word_real out_live /\
  Rabs (fp32_word_real out_masked -
        oa_causal_exact_mean kv_len live score (fun j => fp32_word_real (value j)))
    <= oa_online_relative (oa_online_load eps tiles_diag live) * radius + policy_tiny.
Proof.
  intros E eps kv_len live tile_kv score value radius t Contract [LPos LLe] TPos
    tiles_diag tiles_full width_live width_full Rad Load Room ScoreFin ValFin ValRad TRng
    out_masked out_live.
  pose proof (contract_eps _ _ Contract) as [Eps0 _].
  pose proof (oa_tile_count_pos live tile_kv LPos TPos) as TDPos; fold tiles_diag in TDPos.
  assert (WLivePos : forall r, (r < tiles_diag)%nat -> (0 < width_live r)%nat)
    by (intros r Hr; apply oa_tile_width_pos; lia).
  assert (CountLive : oa_count width_live tiles_diag = live)
    by (apply oa_count_uniform; lia).
  assert (ValLive : forall j, (j < live)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius)
    by (intros j Hj; split; [apply ValFin; lia | apply ValRad; exact Hj]).
  destruct (oa_run_causal_masked_real E eps kv_len live tile_kv score value radius t
    Contract (conj LPos LLe) TPos Rad Load Room ScoreFin ValFin ValRad TRng)
    as [NMFin [NMVal [DMFin DMVal]]].
  fold tiles_diag width_live width_full in NMFin, NMVal, DMFin, DMVal.
  set (mu := fp32_word_real (oa_max width_live score tiles_diag)).
  pose proof (oa_run_invariant E eps width_live score value tiles_diag radius
    Contract TDPos WLivePos Rad
    ltac:(rewrite CountLive; exact Load)
    ltac:(rewrite CountLive; exact Room)
    ltac:(rewrite CountLive; exact ScoreFin)
    ltac:(rewrite CountLive; exact ValLive)
    tiles_diag (le_n tiles_diag)) as NumInv.
  rewrite CountLive in NumInv; fold mu in NumInv.
  destruct policy_one_finite as [OneFin OneVal].
  assert (L1 : 1 <= INR live) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact LPos).
  assert (DenRoom : 8 * INR live * 1 <= policy_overflow) by nra.
  pose proof (oa_run_invariant E eps width_live score (fun _ => policy_one) tiles_diag 1
    Contract TDPos WLivePos ltac:(lra)
    ltac:(rewrite CountLive; exact Load)
    ltac:(rewrite CountLive; exact DenRoom)
    ltac:(rewrite CountLive; exact ScoreFin)
    ltac:(rewrite CountLive; intros j _; cbn beta; rewrite OneVal, Rabs_R1; split; [exact OneFin | lra])
    tiles_diag (le_n tiles_diag)) as DenInv.
  rewrite CountLive in DenInv; fold mu in DenInv; fold (oa_den_run E width_live score tiles_diag) in DenInv.
  assert (DenXEq : oa_mass live score (fun _ => fp32_word_real policy_one) mu = oa_mass live score (fun _ => 1) mu)
    by (unfold oa_mass; apply policy_sum_ext; intros; rewrite OneVal; reflexivity).
  assert (DenMEq : oa_mass live score (fun _ => Rabs (fp32_word_real policy_one)) mu = oa_mass live score (fun _ => 1) mu)
    by (unfold oa_mass; apply policy_sum_ext; intros; rewrite OneVal, Rabs_R1; reflexivity).
  rewrite DenXEq, DenMEq in DenInv.
  destruct (oa_max_exact width_live score tiles_diag TDPos WLivePos
    ltac:(rewrite CountLive; exact ScoreFin) tiles_diag ltac:(lia)) as [_ [_ [j0 [J0 Att]]]].
  rewrite CountLive in J0; fold mu in Att.
  set (A := oa_mass live score (fun j => Rabs (fp32_word_real (value j))) mu) in *.
  set (D := oa_mass live score (fun _ => 1) mu) in *.
  assert (D1 : 1 <= D).
  { unfold D, oa_mass.
    replace 1 with (exp (fp32_word_real (score j0) - mu) * 1) at 1
      by (rewrite Att, Rminus_diag, exp_0; ring).
    apply (policy_sum_term live (fun j => exp (fp32_word_real (score j) - mu) * 1) j0 J0).
    intros j _; pose proof (exp_pos (fp32_word_real (score j) - mu)); lra. }
  assert (AD : A <= radius * D).
  { unfold A, D, oa_mass; rewrite <- policy_sum_scale; apply policy_sum_le; intros j Hj.
    pose proof (ValRad j Hj); pose proof (exp_pos (fp32_word_real (score j) - mu)); nra. }
  pose proof (oa_growth_le_abs_growth eps tiles_diag live Eps0) as [K1 KLeAG].
  destruct (oa_load_abs_growth_bound eps tiles_diag live Eps0 Load) as [[A0 ALe] [AGInv AG2]].
  cbv zeta in A0, ALe, AGInv.
  destruct (oa_load_floor_bound eps radius tiles_diag live Eps0 Rad Load) as [_ BnRad].
  destruct (oa_load_floor_bound eps 1 tiles_diag live Eps0 ltac:(lra) Load) as [BdInv _].
  cbv zeta in BdInv; rewrite Rmult_1_l in BdInv.
  set (a := INR tiles_diag * (eps + exp_sub_abs eps) + INR (tiles_diag + live) * fp32_u) in *.
  set (e := INR tiles_diag * INR live * exp_sub_abs eps + INR (tiles_diag + live) * policy_tiny) in *.
  assert (AE : a + e = oa_online_load eps tiles_diag live) by (unfold a, e, oa_online_load; ring).
  assert (Delta : (oa_growth eps tiles_diag live - 1) + oa_floor eps 1 tiles_diag live <= 1 / 4).
  { assert (H1 : oa_growth eps tiles_diag live - 1 <= a / (1 - a))
      by (replace (a / (1 - a)) with (/ (1 - a) - 1) by (field; lra); lra).
    assert (H2 : (a + e) / (1 - a) <= 1 / 4) by (apply row_div_le; lra).
    replace (a / (1 - a) + e / (1 - a)) with ((a + e) / (1 - a)) in * by (field; lra).
    lra. }
  pose proof (signed_rescaled_size _ _ _ _ _ NumInv) as NumSz.
  pose proof (signed_rescaled_mass_nonneg _ _ _ _ _ NumInv) as AMass0.
  destruct NumInv as [NLFin _]; destruct DenInv as [DLFin [_ DenErr]].
  pose proof (oa_floor_mono eps 1 tiles_diag tiles_diag live live Eps0 ltac:(lra) (le_n _) (le_n _)) as [Bd0 _].
  assert (DenLo : (3 / 4) * D <= fp32_word_real (oa_den_run E width_live score tiles_diag)).
  { apply Rabs_le_inv in DenErr; nra. }
  assert (DenPos : 0 < fp32_word_real (oa_den_run E width_live score tiles_diag)) by nra.
  assert (QuotRoom : Rabs (fp32_word_real (oa_num_run E width_live score value tiles_diag) /
                           fp32_word_real (oa_den_run E width_live score tiles_diag)) <= policy_overflow).
  { unfold Rdiv; rewrite Rabs_mult, Rabs_inv.
    rewrite (Rabs_pos_eq (fp32_word_real (oa_den_run E width_live score tiles_diag))) by lra.
    fold (Rabs (fp32_word_real (oa_num_run E width_live score value tiles_diag)) /
          fp32_word_real (oa_den_run E width_live score tiles_diag)).
    apply Rle_trans with (4 * radius); [| nra].
    apply row_div_le; [exact DenPos |].
    assert (NumUp : Rabs (fp32_word_real (oa_num_run E width_live score value tiles_diag)) <= 3 * radius * D)
      by nra.
    nra. }
  destruct (oa_divide_real_ext _ _ _ _ NLFin NMFin NMVal DLFin DMFin DMVal ltac:(lra) QuotRoom)
    as [OutFin OutEq].
  change (policy_divide (oa_num_run E width_full (oa_causal_mask_score live score) value t)
                        (oa_den_run E width_full (oa_causal_mask_score live score) t))
    with out_masked in OutFin, OutEq.
  change (policy_divide (oa_num_run E width_live score value tiles_diag)
                        (oa_den_run E width_live score tiles_diag))
    with out_live in OutEq.
  destruct (oa_row_bound E eps width_live score value tiles_diag radius
    Contract TDPos WLivePos Rad
    ltac:(rewrite CountLive; exact Load)
    ltac:(rewrite CountLive; exact Room)
    ltac:(rewrite CountLive; exact ScoreFin)
    ltac:(rewrite CountLive; exact ValLive)) as [_ OutErr].
  rewrite CountLive in OutErr; fold out_live in OutErr.
  rewrite oa_exact_mean_causal_prefix by exact LLe.
  split; [exact OutFin | split; [exact OutEq | rewrite OutEq; exact OutErr]].
Qed.

(** ** Full-KV [-inf]-masked three-stage reference equality *)
Lemma policy_add_zero_right : forall x,
  policy_finite x -> Rabs (fp32_word_real x) <= policy_overflow ->
  policy_finite (policy_add x 0%Z) /\ fp32_word_real (policy_add x 0%Z) = fp32_word_real x.
Proof.
  intros x X Bound.
  destruct policy_zero_finite as [ZFin ZVal].
  destruct (policy_add_relative x 0%Z X ZFin ltac:(rewrite ZVal, Rplus_0_r; exact Bound)) as [Fin [Val _]].
  split; [exact Fin | rewrite Val, ZVal, Rplus_0_r; apply policy_round_format, policy_word_format].
Qed.

Lemma policy_fold_add_ext : forall acc n f g,
  (forall j, (j < n)%nat -> f j = g j) ->
  policy_fold_add acc n f = policy_fold_add acc n g.
Proof.
  intros acc n f g Ext; induction n as [|n IH]; cbn [policy_fold_add]; [reflexivity |].
  rewrite IH by (intros j Hj; apply Ext; lia); rewrite Ext by lia; reflexivity.
Qed.

Lemma policy_fold_add_add_range : forall acc a b f,
  policy_fold_add acc (a + b) f =
  policy_fold_add (policy_fold_add acc a f) b (fun j => f (a + j)%nat).
Proof.
  intros acc a b f; induction b as [|b IH]; cbn [policy_fold_add].
  - rewrite Nat.add_0_r; reflexivity.
  - rewrite Nat.add_succ_r; cbn [policy_fold_add]; rewrite IH; reflexivity.
Qed.

Lemma policy_fold_add_zeros : forall acc n f,
  policy_finite acc -> Rabs (fp32_word_real acc) <= policy_overflow ->
  (forall j, (j < n)%nat -> f j = 0%Z) ->
  policy_finite (policy_fold_add acc n f) /\
  fp32_word_real (policy_fold_add acc n f) = fp32_word_real acc.
Proof.
  intros acc n f AFin ABound Zeros; induction n as [|n IH]; cbn [policy_fold_add].
  - split; [exact AFin | reflexivity].
  - destruct (IH (fun j Hj => Zeros j ltac:(lia))) as [PFin PVal].
    rewrite (Zeros n ltac:(lia)).
    destruct (policy_add_zero_right _ PFin ltac:(rewrite PVal; exact ABound)) as [NFin NVal].
    split; [exact NFin | rewrite NVal; exact PVal].
Qed.

Lemma policy_fma_zero_weight_noop : forall w v acc,
  policy_finite w -> fp32_word_real w = 0 ->
  policy_finite v -> policy_finite acc -> Rabs (fp32_word_real acc) <= policy_overflow ->
  policy_finite (policy_fma w v acc) /\
  fp32_word_real (policy_fma w v acc) = fp32_word_real acc.
Proof.
  intros w v acc WFin WVal VFin AFin Bound.
  assert (Room : Rabs (fp32_word_real w * fp32_word_real v + fp32_word_real acc) <= policy_overflow)
    by (rewrite WVal, Rmult_0_l, Rplus_0_l; exact Bound).
  destruct (policy_fma_error w v acc WFin VFin AFin Room) as [Fin [Val _]].
  split; [exact Fin | rewrite Val, WVal, Rmult_0_l, Rplus_0_l; apply policy_round_format, policy_word_format].
Qed.

Lemma policy_fma_chain_real_ext : forall a1 a2 b n,
  (forall k, (k < n)%nat ->
    policy_finite (a1 k) /\ policy_finite (a2 k) /\
    fp32_word_real (a1 k) = fp32_word_real (a2 k) /\ policy_finite (b k)) ->
  (1 + fp32_u) ^ n * policy_product_abs a1 b n + (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny <= policy_overflow ->
  policy_finite (policy_fma_chain a1 b n) /\
  policy_finite (policy_fma_chain a2 b n) /\
  fp32_word_real (policy_fma_chain a1 b n) = fp32_word_real (policy_fma_chain a2 b n) /\
  Rabs (fp32_word_real (policy_fma_chain a1 b n)) <= policy_overflow.
Proof.
  intros a1 a2 b n Words Room.
  pose proof rescaled_constants as [[U0 _] [[Tiny0 _] _]].
  assert (Inv : forall m, (m <= n)%nat ->
    policy_finite (policy_fma_chain a1 b m) /\
    policy_finite (policy_fma_chain a2 b m) /\
    fp32_word_real (policy_fma_chain a1 b m) = fp32_word_real (policy_fma_chain a2 b m) /\
    Rabs (fp32_word_real (policy_fma_chain a1 b m)) <=
      (1 + fp32_u) ^ m * policy_product_abs a1 b m + INR m * (1 + fp32_u) ^ m * policy_tiny).
  { induction m as [|m IH]; intros Hm.
    - unfold policy_fma_chain, policy_product_abs; cbn [policy_fold policy_sum pow INR].
      destruct policy_zero_finite as [ZFin ZVal]; rewrite ZVal, Rabs_R0.
      split; [exact ZFin | split; [exact ZFin | split; [reflexivity | lra]]].
    - destruct (IH ltac:(lia)) as [F1 [F2 [VEq Mag1]]].
      destruct (Words m ltac:(lia)) as [A1Fin [A2Fin [AEq BFin]]].
      unfold policy_fma_chain; cbn [policy_fold].
      fold (policy_fma_chain a1 b m) (policy_fma_chain a2 b m).
      pose proof (policy_pow_ge_one fp32_u m ltac:(lra)) as Pm1.
      pose proof (policy_pow_monotone fp32_u m n ltac:(lra) ltac:(lia)) as PmN.
      pose proof (policy_pow_monotone fp32_u (S m) n ltac:(lra) Hm) as PSmN.
      assert (AbsSm : policy_product_abs a1 b (S m) <= policy_product_abs a1 b n).
      { unfold policy_product_abs; apply policy_sum_prefix; [exact Hm | intros; apply Rabs_pos]. }
      assert (AbsSm0 : 0 <= policy_product_abs a1 b (S m))
        by (unfold policy_product_abs; apply policy_sum_nonneg; intros; apply Rabs_pos).
      assert (StepRoom : Rabs (fp32_word_real (a1 m) * fp32_word_real (b m) +
                               fp32_word_real (policy_fma_chain a1 b m)) <= policy_overflow).
      { eapply Rle_trans; [apply Rabs_triang |].
        assert (TermLe : Rabs (fp32_word_real (a1 m) * fp32_word_real (b m))
          <= (1 + fp32_u) ^ m * Rabs (fp32_word_real (a1 m) * fp32_word_real (b m)))
          by (pose proof (Rabs_pos (fp32_word_real (a1 m) * fp32_word_real (b m))); nra).
        assert (Sum1 : (1 + fp32_u) ^ m * policy_product_abs a1 b (S m)
          <= (1 + fp32_u) ^ n * policy_product_abs a1 b n)
          by (apply Rmult_le_compat; lra).
        assert (Sum2 : INR m * (1 + fp32_u) ^ m * policy_tiny <= (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny).
        { pose proof (pos_INR m); assert (INR m <= INR n + 1) by (pose proof (le_INR m n ltac:(lia)); lra).
          apply Rmult_le_compat_r; [lra | apply Rmult_le_compat; lra]. }
        change (policy_product_abs a1 b (S m))
          with (policy_product_abs a1 b m + Rabs (fp32_word_real (a1 m) * fp32_word_real (b m))) in Sum1.
        lra. }
      destruct (policy_fma_error (a1 m) (b m) (policy_fma_chain a1 b m) A1Fin BFin F1 StepRoom)
        as [NF1 [NV1 _]].
      destruct (policy_fma_error (a2 m) (b m) (policy_fma_chain a2 b m) A2Fin BFin F2
        ltac:(rewrite <- AEq, <- VEq; exact StepRoom)) as [NF2 [NV2 _]].
      assert (NEq : fp32_word_real (policy_fma (a1 m) (b m) (policy_fma_chain a1 b m)) =
                    fp32_word_real (policy_fma (a2 m) (b m) (policy_fma_chain a2 b m)))
        by (rewrite NV1, NV2, AEq, VEq; reflexivity).
      assert (SmRoom : (1 + fp32_u) ^ (S m) * policy_product_abs a1 b (S m) +
        (INR (S m) + 1) * (1 + fp32_u) ^ (S m) * policy_tiny <= policy_overflow).
      { assert (H1 : (1 + fp32_u) ^ (S m) * policy_product_abs a1 b (S m)
          <= (1 + fp32_u) ^ n * policy_product_abs a1 b n)
          by (pose proof (policy_pow_ge_one fp32_u (S m) ltac:(lra)); apply Rmult_le_compat; lra).
        assert (H2 : (INR (S m) + 1) * (1 + fp32_u) ^ (S m) * policy_tiny
          <= (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny).
        { pose proof (pos_INR (S m)); pose proof (policy_pow_ge_one fp32_u (S m) ltac:(lra)).
          assert (INR (S m) + 1 <= INR n + 1) by (pose proof (le_INR (S m) n Hm); lra).
          apply Rmult_le_compat_r; [lra | apply Rmult_le_compat; lra]. }
        lra. }
      destruct (policy_fma_chain_error a1 b (S m)
        ltac:(intros k Hk; destruct (Words k ltac:(lia)) as [? [_ [_ ?]]]; split; assumption)
        SmRoom) as [_ SmErr].
      pose proof (policy_sum_abs_le (S m)
        (fun k => fp32_word_real (a1 k) * fp32_word_real (b k))
        (fun k => Rabs (fp32_word_real (a1 k) * fp32_word_real (b k)))
        ltac:(intros; lra)) as SumLe.
      pose proof (Rabs_triang (policy_product_sum a1 b (S m))
        (fp32_word_real (policy_fma_chain a1 b (S m)) - policy_product_sum a1 b (S m))) as Tri.
      replace (policy_product_sum a1 b (S m) +
        (fp32_word_real (policy_fma_chain a1 b (S m)) - policy_product_sum a1 b (S m)))
        with (fp32_word_real (policy_fma_chain a1 b (S m))) in Tri by ring.
      change (policy_fma_chain a1 b (S m))
        with (policy_fma (a1 m) (b m) (policy_fma_chain a1 b m)) in Tri, SmErr.
      split; [exact NF1 | split; [exact NF2 | split; [exact NEq | unfold policy_product_sum, policy_product_abs in *; lra]]]. }
  destruct (Inv n (le_n n)) as [F1 [F2 [VEq Mag]]].
  pose proof (policy_pow_ge_one fp32_u n ltac:(lra)).
  assert (TLe : INR n * (1 + fp32_u) ^ n * policy_tiny <= (INR n + 1) * (1 + fp32_u) ^ n * policy_tiny)
    by (apply Rmult_le_compat_r; [lra | nra]).
  split; [exact F1 | split; [exact F2 | split; [exact VEq | lra]]].
Qed.

Lemma three_total_causal_masked_real : forall E eps kv_len live kappa score,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat ->
  INR live <= exp (INR kappa) ->
  three_load eps live kappa <= 1 / 4 ->
  row_finite live score ->
  policy_finite (three_total E kv_len (oa_causal_mask_score live score)) /\
  policy_finite (three_total E live score) /\
  3 / 4 <= fp32_word_real (three_total E live score) <= policy_overflow /\
  fp32_word_real (three_total E kv_len (oa_causal_mask_score live score)) =
    fp32_word_real (three_total E live score).
Proof.
  intros E eps kv_len live kappa score Contract [LPos LLe] Width Load Fin.
  pose proof rescaled_constants as [[U0 U1] _].
  pose proof (contract_eps _ _ Contract) as [Eps0 _].
  pose proof (three_sum_budget E eps live kappa score Contract LPos Width Load Fin) as Budget.
  destruct Budget as [[MFin [MUp [j0 [J0 MAtt]]]] [_ [K0 [_ [a [lo [hi [err [CEq [A0 [LoGe [Hi1 [HiLe [ErrLe Word]]]]]]]]]]]]]].
  pose proof (policy_word_nonneg _ _ _ _ Word) as [SPos [[_ _] Err0]].
  destruct Word as [SFin [_ [_ [SRange _]]]].
  set (M := three_maximum live score) in *.
  set (mu := fp32_word_real M) in *.
  set (Z := policy_sum live (fun j => exp (fp32_word_real (score j) - mu))).
  assert (ZGe1 : 1 <= Z).
  { unfold Z; replace 1 with (exp (fp32_word_real (score j0) - mu)) at 1
      by (rewrite MAtt; unfold mu; rewrite Rminus_diag, exp_0; reflexivity).
    apply (policy_sum_term live (fun j => exp (fp32_word_real (score j) - mu)) j0 J0).
    intros; left; apply exp_pos. }
  assert (ZLeN : Z <= INR live).
  { unfold Z; replace (INR live) with (INR live * 1) by ring; apply policy_sum_bounded.
    intros j Hj; rewrite <- exp_0; apply policy_exp_monotone; pose proof (MUp j Hj); fold mu in H; lra. }
  pose proof (policy_lower_average live (fun j => fp32_word_real (score j) - mu) fp32_u (INR kappa)
    ltac:(lra) Width ZGe1) as DBound.
  pose proof (policy_upper_average live (fun j => fp32_word_real (score j) - mu) fp32_u (INR kappa)
    ltac:(lra) Width ZGe1) as UBound.
  destruct (row_sum_factors (INR kappa) a lo hi err K0 A0 LoGe Hi1 HiLe (conj Err0 ErrLe)
    ltac:(rewrite <- CEq; exact Load)) as [SL SH].
  rewrite <- CEq in SL, SH.
  assert (LoPos : 0 <= lo) by (assert (a <= 1 / 4) by (unfold row_sum_tiny in *; pose proof (pos_INR kappa); nra); lra).
  assert (SLo : 3 / 4 <= fp32_word_real (three_total E live score)).
  { assert (H1 : lo * (exp (-(fp32_u * INR kappa)) * Z) <= lo * policy_sum live (row_lower score mu))
      by (apply Rmult_le_compat_l; [exact LoPos | exact DBound]).
    assert (H2 : err <= err * Z) by nra.
    nra. }
  assert (NCap : INR live <= 4194305).
  { unfold three_load, row_sum_tiny in Load.
    destruct live as [|m]; [lia |]; cbn [Nat.pred] in *; rewrite S_INR.
    pose proof (pos_INR kappa); assert (0 <= fp32_u * INR kappa) by nra.
    rewrite fp32_u_value in *; lra. }
  assert (SHi : fp32_word_real (three_total E live score) <= policy_overflow).
  { assert (H1 : hi * policy_sum live (row_upper score mu) <= hi * (exp (fp32_u * INR kappa) * Z))
      by (apply Rmult_le_compat_l; [lra | exact UBound]).
    assert (H2 : err <= err * Z) by nra.
    assert (H3 : / (1 - three_load eps live kappa) <= 4 / 3)
      by (rewrite <- (Rinv_inv (4 / 3)); apply Rinv_le_contravar; lra).
    assert (H4 : fp32_word_real (three_total E live score) <= (4 / 3) * INR live) by nra.
    unfold policy_overflow; lra. }
  set (ms := oa_causal_mask_score live score).
  assert (TotEq :
    policy_finite (three_total E kv_len ms) /\
    fp32_word_real (three_total E kv_len ms) = fp32_word_real (three_total E live score)).
  { change (three_total E kv_len ms)
      with (policy_fold_add 0%Z kv_len (three_term E ms (three_maximum kv_len (oa_causal_mask_score live score)))).
    rewrite (three_maximum_causal_masked kv_len live score (conj LPos LLe) Fin).
    fold M.
    replace kv_len with (live + (kv_len - live))%nat by lia.
    rewrite policy_fold_add_add_range.
    assert (Head : policy_fold_add 0%Z live (three_term E ms M) = three_total E live score).
    { unfold three_total; fold M; apply policy_fold_add_ext; intros j Hj.
      unfold three_term, ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_lt j live) Hj); reflexivity. }
    rewrite Head.
    apply policy_fold_add_zeros; [exact SFin | rewrite Rabs_pos_eq; lra |].
    intros j _; unfold three_term, ms, oa_causal_mask_score.
    rewrite (proj2 (Nat.ltb_ge (live + j) live) ltac:(lia)).
    exact (proj2 (causal_masked_term_zero E eps M Contract) MFin). }
  exact (conj (proj1 TotEq) (conj SFin (conj (conj SLo SHi) (proj2 TotEq)))).
Qed.

Lemma three_output_causal_masked_real : forall E eps kv_len live kappa score,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat ->
  INR live <= exp (INR kappa) ->
  three_load eps live kappa <= 1 / 4 ->
  row_finite live score ->
  (forall i, (i < live)%nat ->
    policy_finite (three_output E kv_len (oa_causal_mask_score live score) i) /\
    policy_finite (three_output E live score i) /\
    fp32_word_real (three_output E kv_len (oa_causal_mask_score live score) i) =
      fp32_word_real (three_output E live score i)) /\
  (forall i, (live <= i < kv_len)%nat ->
    policy_finite (three_output E kv_len (oa_causal_mask_score live score) i) /\
    fp32_word_real (three_output E kv_len (oa_causal_mask_score live score) i) = 0).
Proof.
  intros E eps kv_len live kappa score Contract [LPos LLe] Width Load Fin.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] [Floor0 _]]].
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  set (ms := oa_causal_mask_score live score).
  destruct (three_total_causal_masked_real E eps kv_len live kappa score Contract (conj LPos LLe) Width Load Fin)
    as [TFFin [TLFin [[TLo THi] TEq]]]; fold ms in TFFin, TEq.
  destruct policy_one_finite as [OneFin OneVal].
  assert (InvRoom : Rabs (fp32_word_real policy_one / fp32_word_real (three_total E live score)) <= policy_overflow).
  { rewrite OneVal, Rabs_pos_eq by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
    apply Rle_trans with (4 / 3); [apply row_div_le; lra | unfold policy_overflow; lra]. }
  destruct (policy_divide_error policy_one (three_total E live score) OneFin TLFin ltac:(lra) InvRoom)
    as [InvLFin [InvLVal InvLErr]].
  destruct (oa_divide_real_ext policy_one policy_one (three_total E live score) (three_total E kv_len ms)
    OneFin OneFin eq_refl TLFin TFFin TEq ltac:(lra) InvRoom) as [InvFFin InvEq].
  fold (three_inverse E live score) in InvLFin, InvLVal, InvLErr, InvEq.
  fold (three_inverse E kv_len ms) in InvFFin, InvEq.
  assert (InvMag : Rabs (fp32_word_real (three_inverse E live score)) <= 2).
  { rewrite OneVal in InvLErr.
    assert (Q : Rabs (1 / fp32_word_real (three_total E live score)) <= 4 / 3).
    { rewrite Rabs_pos_eq by (unfold Rdiv; apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]).
      apply row_div_le; lra. }
    pose proof (Rabs_triang (1 / fp32_word_real (three_total E live score))
      (fp32_word_real (three_inverse E live score) - 1 / fp32_word_real (three_total E live score))) as Tri.
    replace (1 / fp32_word_real (three_total E live score) +
      (fp32_word_real (three_inverse E live score) - 1 / fp32_word_real (three_total E live score)))
      with (fp32_word_real (three_inverse E live score)) in Tri by ring.
    rewrite fp32_u_value, policy_tiny_value in *; lra. }
  destruct (three_maximum_exact live score LPos Fin) as [MFin [MUp _]].
  assert (MaxEq : three_maximum kv_len ms = three_maximum live score)
    by (exact (three_maximum_causal_masked kv_len live score (conj LPos LLe) Fin)).
  split.
  - intros i Hi; fold ms; unfold three_output; rewrite MaxEq.
    assert (MsI : ms i = score i)
      by (unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_lt i live) Hi); reflexivity).
    rewrite MsI.
    destruct (contract_subtract_exp E eps (score i) (three_maximum live score)
      Contract (Fin i Hi) MFin (MUp i Hi)) as [EFin [ENonneg [_ EHi]]].
    assert (ExpLe : fp32_word_real (E (policy_subtract (score i) (three_maximum live score))) <= 2).
    { assert (E1 : exp ((1 - fp32_u) * (fp32_word_real (score i) - fp32_word_real (three_maximum live score))) <= 1)
        by (apply Rle_trans with (exp 0); [apply policy_exp_monotone; pose proof (MUp i Hi); nra | rewrite exp_0; lra]).
      rewrite policy_exp_floor_value in *; nra. }
    assert (ProdRoom : Rabs (fp32_word_real (E (policy_subtract (score i) (three_maximum live score))) *
                             fp32_word_real (three_inverse E live score)) <= policy_overflow).
    { rewrite Rabs_mult, (Rabs_pos_eq (fp32_word_real (E _))) by exact ENonneg.
      assert (H : fp32_word_real (E (policy_subtract (score i) (three_maximum live score))) *
                  Rabs (fp32_word_real (three_inverse E live score)) <= 2 * 2)
        by (apply Rmult_le_compat; [exact ENonneg | apply Rabs_pos | exact ExpLe | exact InvMag]).
      unfold policy_overflow; lra. }
    destruct (policy_multiply_error _ _ EFin InvLFin ProdRoom) as [PLFin [PLVal _]].
    destruct (policy_multiply_error _ _ EFin InvFFin ltac:(rewrite InvEq; exact ProdRoom)) as [PFFin [PFVal _]].
    split; [exact PFFin | split; [exact PLFin | rewrite PFVal, PLVal, InvEq; reflexivity]].
  - intros i [HiGe HiLt]; fold ms; unfold three_output; rewrite MaxEq.
    assert (MsI : ms i = policy_negative_infinity)
      by (unfold ms, oa_causal_mask_score; rewrite (proj2 (Nat.ltb_ge i live) HiGe); reflexivity).
    rewrite MsI, (proj2 (causal_masked_term_zero E eps _ Contract) MFin).
    destruct policy_zero_finite as [ZFin ZVal].
    destruct (policy_multiply_error 0%Z (three_inverse E kv_len ms) ZFin InvFFin
      ltac:(rewrite ZVal, Rmult_0_l, Rabs_R0; unfold policy_overflow; lra)) as [PFin [PVal _]].
    split; [exact PFin | rewrite PVal, ZVal, Rmult_0_l; apply policy_round_format, generic_format_0].
Qed.

Theorem oa_three_stage_causal_masked_eq : forall E eps kv_len live kappa score value radius,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat ->
  INR kv_len <= exp (INR kappa) ->
  three_load eps kv_len kappa <= 1 / 4 ->
  1 <= radius ->
  8 * INR kv_len * radius <= policy_overflow ->
  row_finite live score ->
  row_finite kv_len value ->
  (forall j, (j < live)%nat -> Rabs (fp32_word_real (value j)) <= radius) ->
  policy_finite (oa_three_stage_reference E kv_len (oa_causal_mask_score live score) value) /\
  fp32_word_real (oa_three_stage_reference E kv_len (oa_causal_mask_score live score) value) =
    fp32_word_real (oa_three_stage_reference E live score value).
Proof.
  intros E eps kv_len live kappa score value radius Contract [LPos LLe] Width Load Rad Room ScoreFin ValFin ValRad.
  pose proof rescaled_constants as [[U0 U1] [[Tiny0 _] _]].
  pose proof (contract_eps _ _ Contract) as [Eps0 Eps1].
  assert (LiveWidth : INR live <= exp (INR kappa))
    by (eapply Rle_trans; [apply le_INR; exact LLe | exact Width]).
  assert (LiveLoad : three_load eps live kappa <= 1 / 4)
    by (eapply Rle_trans; [apply oa_three_load_mono; exact LLe | exact Load]).
  assert (LiveRoom : 8 * INR live * radius <= policy_overflow)
    by (assert (INR live <= INR kv_len) by (apply le_INR; exact LLe); nra).
  set (ms := oa_causal_mask_score live score).
  destruct (three_output_causal_masked_real E eps kv_len live kappa score Contract (conj LPos LLe) LiveWidth LiveLoad ScoreFin)
    as [OutPrefix OutMask]; fold ms in OutPrefix, OutMask.
  set (prob := three_output E live score).
  set (p := row_exact live score).
  set (c := three_load eps live kappa) in *.
  set (rr := row_relative eps c).
  set (ar := row_absolute eps c).
  assert (Prob : forall j, (j < live)%nat ->
    policy_finite (prob j) /\ Rabs (fp32_word_real (prob j) - p j) <= rr * p j + ar)
    by (intros j Hj; exact (three_softmax_bound E eps live kappa score j Contract LPos LiveWidth LiveLoad ScoreFin Hj)).
  assert (PPos : forall j, 0 <= p j)
    by (intros j; left; exact (policy_softmax_positive live (fun i => fp32_word_real (score i)) j LPos)).
  assert (PSum : policy_sum live p = 1)
    by (exact (policy_softmax_sum live (fun i => fp32_word_real (score i)) LPos)).
  assert (Nu : INR live * fp32_u <= 1 / 2).
  { unfold c, three_load, row_sum_tiny in LiveLoad.
    destruct live as [|m]; [lia |]; cbn [Nat.pred] in *; rewrite S_INR.
    pose proof (pos_INR kappa); assert (0 <= fp32_u * INR kappa) by nra; lra. }
  assert (G2 : 1 <= (1 + fp32_u) ^ live <= 2)
    by (split; [apply policy_pow_ge_one; lra | apply online_pow_two; exact Nu]).
  assert (NCap : INR live <= 4194305).
  { unfold c, three_load, row_sum_tiny in LiveLoad.
    destruct live as [|m]; [lia |]; cbn [Nat.pred] in *; rewrite S_INR.
    pose proof (pos_INR kappa); assert (0 <= fp32_u * INR kappa) by nra.
    rewrite fp32_u_value in *; lra. }
  assert (C0 : 0 <= c)
    by (unfold c, three_load, row_sum_tiny; pose proof (pos_INR (Nat.pred live)); pose proof (pos_INR kappa); nra).
  assert (RR_bound : 0 <= rr <= 1 / 2).
  { unfold rr, row_relative.
    assert (Inv : 1 <= / (1 - c) <= 4 / 3)
      by (split; [rewrite <- Rinv_1; apply Rinv_le_contravar; lra | rewrite <- (Rinv_inv (4 / 3)); apply Rinv_le_contravar; lra]).
    assert (P : 1 <= (1 + fp32_u) ^ 2 * (1 + eps) <= 101 / 100) by (rewrite fp32_u_value; cbn [pow]; nra).
    unfold Rdiv; split; nra. }
  assert (AR_bound : 0 <= ar <= 1 / 10000000).
  { unfold ar, row_absolute.
    assert (Inv : 1 <= / (1 - c) <= 4 / 3)
      by (split; [rewrite <- Rinv_1; apply Rinv_le_contravar; lra | rewrite <- (Rinv_inv (4 / 3)); apply Rinv_le_contravar; lra]).
    assert (P : 1 <= (1 + fp32_u) ^ 2 * (1 + eps) <= 101 / 100) by (rewrite fp32_u_value; cbn [pow]; nra).
    assert (Q : 0 <= (1 + fp32_u) ^ 2 * (1 + eps) / (1 - c) <= 2) by (unfold Rdiv; nra).
    rewrite fp32_u_value; split; nra. }
  assert (Norm : policy_product_abs prob value live <= radius * (1 + rr + INR live * ar)).
  { unfold policy_product_abs.
    apply Rle_trans with (policy_sum live (fun j => radius * ((1 + rr) * p j + ar))).
    - apply policy_sum_le; intros j Hj.
      destruct (Prob j Hj) as [_ B]; pose proof (ValRad j Hj) as Hv.
      rewrite Rabs_mult.
      pose proof (Rabs_triang (p j) (fp32_word_real (prob j) - p j)) as Sz.
      replace (p j + (fp32_word_real (prob j) - p j)) with (fp32_word_real (prob j)) in Sz by ring.
      rewrite (Rabs_pos_eq (p j)) in Sz by apply PPos.
      eapply Rle_trans with (((1 + rr) * p j + ar) * radius);
        [apply Rmult_le_compat; try apply Rabs_pos; lra | right; ring].
    - rewrite policy_sum_scale, policy_sum_plus, policy_sum_scale, policy_sum_const, PSum; lra. }
  assert (FmaRoom : (1 + fp32_u) ^ live * policy_product_abs prob value live +
      (INR live + 1) * (1 + fp32_u) ^ live * policy_tiny <= policy_overflow).
  { assert (Factor : 1 + rr + INR live * ar <= 2)
      by (pose proof (pos_INR live); assert (INR live * ar <= 4194305 * (1 / 10000000)) by (apply Rmult_le_compat; lra); lra).
    assert (AbsPos : 0 <= policy_product_abs prob value live)
      by (unfold policy_product_abs; apply policy_sum_nonneg; intros; apply Rabs_pos).
    assert (H1 : (1 + fp32_u) ^ live * policy_product_abs prob value live <= 2 * (2 * radius))
      by (apply Rmult_le_compat; [lra | exact AbsPos | lra | eapply Rle_trans; [exact Norm | nra]]).
    assert (H2 : (INR live + 1) * (1 + fp32_u) ^ live * policy_tiny <= 1)
      by (pose proof (pos_INR live); rewrite policy_tiny_value;
          assert ((INR live + 1) * (1 + fp32_u) ^ live <= 4194306 * 2) by (apply Rmult_le_compat; lra); lra).
    assert (N1 : 1 <= INR live) by (replace 1 with (INR 1) by reflexivity; apply le_INR; exact LPos).
    nra. }
  destruct (policy_fma_chain_real_ext prob (three_output E kv_len ms) value live
    ltac:(intros k Hk; destruct (OutPrefix k Hk) as [FM [FL Eq]]; split; [exact FL | split; [exact FM | split; [symmetry; exact Eq | apply ValFin; lia]]])
    FmaRoom) as [LiveFin [HeadFin [HeadEq LiveMag]]].
  unfold oa_three_stage_reference; fold ms prob.
  set (prob_m := three_output E kv_len ms) in *.
  change (policy_fma_chain prob_m value kv_len)
    with (policy_fold (fun k acc => policy_fma (prob_m k) (value k) acc) 0%Z kv_len).
  replace kv_len with (live + (kv_len - live))%nat by lia.
  rewrite policy_fold_add_range.
  fold (policy_fma_chain prob_m value live).
  assert (TailNoop : forall n, (n <= kv_len - live)%nat ->
    policy_finite (policy_fold (fun j a => policy_fma (prob_m (live + j)%nat) (value (live + j)%nat) a)
      (policy_fma_chain prob_m value live) n) /\
    fp32_word_real (policy_fold (fun j a => policy_fma (prob_m (live + j)%nat) (value (live + j)%nat) a)
      (policy_fma_chain prob_m value live) n) =
      fp32_word_real (policy_fma_chain prob value live)).
  { induction n as [|n IH]; intros Hn; cbn [policy_fold].
    - split; [exact HeadFin | symmetry; exact HeadEq].
    - destruct (IH ltac:(lia)) as [PFin PVal].
      destruct (OutMask (live + n)%nat ltac:(lia)) as [WFin WZero].
      destruct (policy_fma_zero_weight_noop _ (value (live + n)%nat) _
        WFin WZero (ValFin (live + n)%nat ltac:(lia)) PFin ltac:(rewrite PVal; exact LiveMag)) as [NFin NVal].
      split; [exact NFin | rewrite NVal; exact PVal]. }
  exact (TailNoop (kv_len - live)%nat (le_n _)).
Qed.

Theorem oa_causal_masked_vs_three_stage : forall E eps kv_len live tile_kv score value kappa radius,
  softmax_exp_contract E eps ->
  (0 < live <= kv_len)%nat ->
  (0 < tile_kv)%nat ->
  let tiles_diag := oa_tile_count live tile_kv in
  let tiles_full := oa_tile_count kv_len tile_kv in
  let width_full := oa_tile_width kv_len tile_kv in
  let ms := oa_causal_mask_score live score in
  INR kv_len <= exp (INR kappa) ->
  1 <= radius ->
  oa_online_load eps tiles_diag live <= 1 / 8 ->
  three_load eps kv_len kappa <= 1 / 4 ->
  8 * INR kv_len * radius <= policy_overflow ->
  row_finite live score ->
  row_finite kv_len value ->
  (forall j, (j < live)%nat -> Rabs (fp32_word_real (value j)) <= radius) ->
  let online_diag := oa_output E width_full ms value tiles_diag in
  let online_full := oa_output E width_full ms value tiles_full in
  let staged_full := oa_three_stage_reference E kv_len ms value in
  let staged_live := oa_three_stage_reference E live score value in
  let exact := oa_causal_exact_mean kv_len live score (fun j => fp32_word_real (value j)) in
  let ro := oa_online_relative (oa_online_load eps tiles_diag live) in
  let rr := oa_three_stage_relative eps live kappa in
  let ar := oa_three_stage_absolute live in
  policy_finite online_diag /\
  policy_finite online_full /\
  policy_finite staged_full /\
  policy_finite staged_live /\
  fp32_word_real online_full = fp32_word_real online_diag /\
  fp32_word_real staged_full = fp32_word_real staged_live /\
  Rabs (fp32_word_real online_diag - exact) <= ro * radius + policy_tiny /\
  Rabs (fp32_word_real online_full - exact) <= ro * radius + policy_tiny /\
  Rabs (fp32_word_real staged_full - exact) <= rr * radius + ar /\
  Rabs (fp32_word_real online_diag - fp32_word_real staged_full) <= (ro + rr) * radius + (policy_tiny + ar) /\
  Rabs (fp32_word_real online_full - fp32_word_real staged_full) <= (ro + rr) * radius + (policy_tiny + ar) /\
  Rabs (fp32_word_real online_diag - fp32_word_real staged_live) <= (ro + rr) * radius + (policy_tiny + ar) /\
  Rabs (fp32_word_real online_full - fp32_word_real staged_live) <= (ro + rr) * radius + (policy_tiny + ar).
Proof.
  intros E eps kv_len live tile_kv score value kappa radius Contract [LPos LLe] TPos
    tiles_diag tiles_full width_full ms Width Rad Load RefLoad Room ScoreFin ValFin ValRad
    online_diag online_full staged_full staged_live exact ro rr ar.
  assert (TDF : (tiles_diag <= tiles_full)%nat)
    by (unfold tiles_diag, tiles_full; apply oa_tile_count_mono; lia).
  assert (LiveRoom : 8 * INR live * radius <= policy_overflow)
    by (assert (INR live <= INR kv_len) by (apply le_INR; exact LLe); nra).
  destruct (oa_causal_masked_output_bound E eps kv_len live tile_kv score value radius tiles_diag
    Contract (conj LPos LLe) TPos Rad Load LiveRoom ScoreFin ValFin ValRad (conj (le_n _) TDF))
    as [DiagFin [DiagEq DiagErr]].
  cbv zeta in DiagFin, DiagEq, DiagErr; fold tiles_diag width_full ms online_diag exact ro in DiagFin, DiagEq, DiagErr.
  destruct (oa_causal_masked_output_bound E eps kv_len live tile_kv score value radius tiles_full
    Contract (conj LPos LLe) TPos Rad Load LiveRoom ScoreFin ValFin ValRad (conj TDF (le_n _)))
    as [FullFin [FullEq FullErr]].
  cbv zeta in FullFin, FullEq, FullErr; fold tiles_diag tiles_full width_full ms online_full exact ro in FullFin, FullEq, FullErr.
  destruct (oa_three_stage_causal_masked_eq E eps kv_len live kappa score value radius
    Contract (conj LPos LLe) Width RefLoad Rad Room ScoreFin ValFin ValRad)
    as [SFullFin SFullEq]; fold ms staged_full staged_live in SFullFin, SFullEq.
  assert (TDPos : (0 < tiles_diag)%nat) by (apply oa_tile_count_pos; lia).
  assert (WLivePos : forall r, (r < tiles_diag)%nat -> (0 < oa_tile_width live tile_kv r)%nat)
    by (intros r Hr; apply oa_tile_width_pos; lia).
  assert (CountLive : oa_count (oa_tile_width live tile_kv) tiles_diag = live)
    by (apply oa_count_uniform; lia).
  assert (ValLive : forall j, (j < live)%nat -> policy_finite (value j) /\ Rabs (fp32_word_real (value j)) <= radius)
    by (intros j Hj; split; [apply ValFin; lia | apply ValRad; exact Hj]).
  destruct (oa_causal_prefix_refines E eps kv_len live (oa_tile_width live tile_kv) score value tiles_diag kappa radius
    Contract (conj LPos LLe) TDPos WLivePos CountLive Width Rad Load RefLoad Room ScoreFin ValLive)
    as [_ [SLiveFin [_ [SLiveErr DistLive]]]].
  cbv zeta in SLiveFin, SLiveErr, DistLive; fold staged_live exact ro rr ar in SLiveFin, SLiveErr, DistLive.
  assert (OnlineEq : fp32_word_real online_full = fp32_word_real online_diag) by (rewrite FullEq, DiagEq; reflexivity).
  assert (SFullErr : Rabs (fp32_word_real staged_full - exact) <= rr * radius + ar)
    by (rewrite SFullEq; exact SLiveErr).
  assert (DistDiagLive : Rabs (fp32_word_real online_diag - fp32_word_real staged_live) <= (ro + rr) * radius + (policy_tiny + ar))
    by (rewrite DiagEq; exact DistLive).
  assert (DistFullLive : Rabs (fp32_word_real online_full - fp32_word_real staged_live) <= (ro + rr) * radius + (policy_tiny + ar))
    by (rewrite OnlineEq; exact DistDiagLive).
  assert (DistDiagFull : Rabs (fp32_word_real online_diag - fp32_word_real staged_full) <= (ro + rr) * radius + (policy_tiny + ar))
    by (rewrite SFullEq; exact DistDiagLive).
  assert (DistFullFull : Rabs (fp32_word_real online_full - fp32_word_real staged_full) <= (ro + rr) * radius + (policy_tiny + ar))
    by (rewrite OnlineEq; exact DistDiagFull).
  exact (conj DiagFin (conj FullFin (conj SFullFin (conj SLiveFin (conj OnlineEq (conj SFullEq
    (conj DiagErr (conj FullErr (conj SFullErr (conj DistDiagFull (conj DistFullFull (conj DistDiagLive DistFullLive)))))))))))).
Qed.
