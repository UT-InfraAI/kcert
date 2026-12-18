(** * Multi-Precision (BF16, FP16, FP8), Ring Attention Online-Softmax, and
      Fused GEMM+AllReduce+RMSNorm Collective Numerical Error Bounds
      (Layer 1 Analysis)

    Extends [Kcert.Analyses.collective.CollectiveFloatBounds] with:

    1. Parametric IEEE 754 binary floating-point Higham reduction envelopes
       ([ieee_binary_fmt], [u_fmt], [eta_fmt], [ftz_fmt], [fmax_fmt],
       [gamma_fmt], [fmt_red_envelope], [fmt_red_envelope_ftz]) instantiated
       for BF16 ([prec = 8, emax = 128]), FP16 ([prec = 11, emax = 16],
       [fmax_f16 = 65504]), and FP32 ([prec = 24, emax = 128]).
    2. Native BF16 collective reduction envelopes ([bf16_native_allreduce_envelope])
       and FP32-accumulated BF16 collective envelopes with final narrowing
       ([bf16_fp32_accum_allreduce_envelope], [bf16_fp32_tree_allreduce_envelope]).
    3. Native FP16 collective reduction envelopes with explicit [65504] overflow
       guards in both IEEE gradual-underflow ([eta_f16]) and FTZ ([ftz_f16])
       modes ([fp16_native_allreduce_envelope], [fp16_native_ftz_allreduce_envelope]),
       plus FP32-accumulated FP16 collectives ([fp16_fp32_accum_allreduce_envelope],
       [fp16_fp32_tree_allreduce_envelope]).
    4. FP8 ([E4M3] / [E5M2]) WGMMA + Tier-3 FP32 collective error composition
       ([fp8_gemm_collective_error_compose], [fp8_wgmma_ring_f32_allreduce_end_to_end],
       [fp8_wgmma_tree_f32_allreduce_end_to_end]) matching KCert's H100/GH200
       FP8 WGMMA conformance budgets ([34 * 2^-10] for E4M3, [34 * 2^-11] for E5M2).
    5. Ring Attention online-softmax cross-rank error composition
       ([ring_attention_online_softmax_compose],
       [ring_attention_online_softmax_f32_ring_end_to_end]) with exact
       associative/commutative global maximum ([list_Rmax_perm]), rescaling
       weight perturbation, collective denominator/numerator errors, and
       explicit denominator positivity guard [L_hat >= L - err_L > 0].
    6. Fused GEMM + AllReduce + RMSNorm end-to-end error composition
       ([gemm_allreduce_rmsnorm_error_compose],
       [gemm_allreduce_rmsnorm_vector_end_to_end]) together with explicit
       concrete RMSNorm Lipschitz bounds ([rmsnorm_lipschitz_bound],
       [rmsnorm_scalar_lipschitz_bound]).

    Strictly Layer 1 ([Kcert.Analyses]). Zero custom axioms (at most KCert's 4
    standard Reals/Flocq axioms). Zero Admitted. *)

From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Flocq.Prop Require Import Relative.
From Kcert.Analyses.numerics Require Import AtomicFloatReduction.
From Kcert.Analyses.collective Require Import CollectiveFloatBounds.
Import ListNotations.
Open Scope R_scope.

(** ** 1. Parametric IEEE 754 Binary Format and Higham Reduction Envelopes *)

Record ieee_binary_fmt := {
  fmt_prec : Z;
  fmt_emax : Z;
  fmt_prec_gt_1 : (1 < fmt_prec)%Z;
  fmt_prec_lt_emax : BinarySingleNaN.Prec_lt_emax fmt_prec fmt_emax
}.

Lemma fmt_prec_gt_0 (F : ieee_binary_fmt) : Prec_gt_0 (fmt_prec F).
Proof.
  unfold Prec_gt_0. pose proof (fmt_prec_gt_1 F). lia.
Qed.

Definition fmt_emin (F : ieee_binary_fmt) : Z :=
  (3 - fmt_emax F - fmt_prec F)%Z.

Definition fmt_float (F : ieee_binary_fmt) : Type :=
  Binary.binary_float (fmt_prec F) (fmt_emax F).

Lemma fmt_qnan_pl (F : ieee_binary_fmt) :
  Binary.nan_pl (fmt_prec F) 1 = true.
Proof.
  unfold Binary.nan_pl. cbn.
  pose proof (fmt_prec_gt_1 F).
  apply Z.ltb_lt. lia.
Qed.

Definition fmt_qnan (F : ieee_binary_fmt) :
  {x : fmt_float F | Binary.is_nan (fmt_prec F) (fmt_emax F) x = true} :=
  exist _ (@Binary.B754_nan (fmt_prec F) (fmt_emax F) false 1 (fmt_qnan_pl F)) eq_refl.

Definition fmt_zero (F : ieee_binary_fmt) : fmt_float F :=
  Binary.B754_zero (fmt_prec F) (fmt_emax F) false.

Definition fmt_to_R (F : ieee_binary_fmt) (x : fmt_float F) : R :=
  Binary.B2R (fmt_prec F) (fmt_emax F) x.

Definition fmt_is_finite (F : ieee_binary_fmt) (x : fmt_float F) : bool :=
  Binary.is_finite (fmt_prec F) (fmt_emax F) x.

Definition fmt_add (F : ieee_binary_fmt) (x y : fmt_float F) : fmt_float F :=
  Binary.Bplus (fmt_prec F) (fmt_emax F) (fmt_prec_gt_0 F) (fmt_prec_lt_emax F)
    (fun _ _ => fmt_qnan F) BinarySingleNaN.mode_NE x y.

(** Unit roundoff [u = 2^-p], gradual-underflow half-subnormal floor
    [eta = 2^(emin - 1)], FTZ minimum-normal flush floor [ftz = 2^(2 - emax)],
    and largest finite value [fmax = (2 - 2^(1 - p)) * 2^(emax - 1)]. *)
Definition u_fmt (F : ieee_binary_fmt) : R :=
  bpow radix2 (- fmt_prec F).

Definition eta_fmt (F : ieee_binary_fmt) : R :=
  bpow radix2 (fmt_emin F - 1).

Definition ftz_fmt (F : ieee_binary_fmt) : R :=
  bpow radix2 (2 - fmt_emax F).

Definition fmax_fmt (F : ieee_binary_fmt) : R :=
  (2 - bpow radix2 (1 - fmt_prec F)) * bpow radix2 (fmt_emax F - 1).

Definition gamma_fmt (F : ieee_binary_fmt) (n : nat) : R :=
  (INR n * u_fmt F) / (1 - INR n * u_fmt F).

Definition fmt_red_envelope (F : ieee_binary_fmt) (d m : nat) (S : R) : R :=
  gamma_fmt F d * S + (INR m / (1 - INR d * u_fmt F)) * eta_fmt F.

Definition fmt_red_envelope_ftz (F : ieee_binary_fmt) (d m : nat) (S : R) : R :=
  gamma_fmt F d * S + (INR m / (1 - INR d * u_fmt F)) * ftz_fmt F.

Lemma u_fmt_pos : forall F, 0 < u_fmt F.
Proof. intro F. unfold u_fmt. apply bpow_gt_0. Qed.

Lemma eta_fmt_pos : forall F, 0 < eta_fmt F.
Proof. intro F. unfold eta_fmt. apply bpow_gt_0. Qed.

Lemma ftz_fmt_pos : forall F, 0 < ftz_fmt F.
Proof. intro F. unfold ftz_fmt. apply bpow_gt_0. Qed.

Lemma eta_fmt_le_ftz_fmt : forall F, eta_fmt F <= ftz_fmt F.
Proof.
  intro F. unfold eta_fmt, ftz_fmt, fmt_emin.
  apply bpow_le. pose proof (fmt_prec_gt_1 F). lia.
Qed.

Lemma fmax_fmt_eq_sub : forall F,
  fmax_fmt F = bpow radix2 (fmt_emax F) - bpow radix2 (fmt_emax F - fmt_prec F).
Proof.
  intro F. unfold fmax_fmt.
  rewrite Rmult_minus_distr_r.
  replace (2 * bpow radix2 (fmt_emax F - 1)) with (bpow radix2 (fmt_emax F)).
  - rewrite <- bpow_plus.
    replace (1 - fmt_prec F + (fmt_emax F - 1))%Z with (fmt_emax F - fmt_prec F)%Z by lia.
    reflexivity.
  - replace (fmt_emax F) with (1 + (fmt_emax F - 1))%Z at 1 by lia.
    rewrite bpow_plus. change (bpow radix2 1) with 2. reflexivity.
Qed.

Lemma fmax_fmt_lt_bpow_emax : forall F,
  fmax_fmt F < bpow radix2 (fmt_emax F).
Proof.
  intro F. rewrite fmax_fmt_eq_sub.
  pose proof (bpow_gt_0 radix2 (fmt_emax F - fmt_prec F)). lra.
Qed.

Lemma fmax_fmt_pos : forall F, 0 < fmax_fmt F.
Proof.
  intro F. rewrite fmax_fmt_eq_sub.
  assert (Hlt : bpow radix2 (fmt_emax F - fmt_prec F) < bpow radix2 (fmt_emax F)).
  { apply bpow_lt. pose proof (fmt_prec_gt_1 F). lia. }
  lra.
Qed.

Lemma gamma_fmt_nonneg : forall F n,
  INR n * u_fmt F < 1 -> 0 <= gamma_fmt F n.
Proof.
  intros F n Hnu. unfold gamma_fmt, Rdiv.
  pose proof (pos_INR n). pose proof (u_fmt_pos F).
  apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra].
Qed.

Lemma fmt_red_envelope_le_ftz : forall F d m S,
  INR d * u_fmt F < 1 ->
  fmt_red_envelope F d m S <= fmt_red_envelope_ftz F d m S.
Proof.
  intros F d m S Hdu. unfold fmt_red_envelope, fmt_red_envelope_ftz, Rdiv.
  pose proof (eta_fmt_le_ftz_fmt F) as Hle.
  pose proof (pos_INR m) as Hm.
  assert (Hinv : 0 < / (1 - INR d * u_fmt F)) by (apply Rinv_0_lt_compat; lra).
  assert (Hcoeff : 0 <= INR m * / (1 - INR d * u_fmt F)) by nra.
  nra.
Qed.

(** Parametric IEEE 754 RNE single-step rounding error bound from Flocq's
    [Relative.error_N_FLT]. *)
Lemma fmt_round_error : forall (F : ieee_binary_fmt) (x : R),
  Rabs (round radix2 (SpecFloat.fexp (fmt_prec F) (fmt_emax F))
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x - x)
  <= u_fmt F * Rabs x + eta_fmt F.
Proof.
  intros F x.
  change (SpecFloat.fexp (fmt_prec F) (fmt_emax F))
    with (FLT_exp (fmt_emin F) (fmt_prec F)).
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
    with (Znearest (fun z => negb (Z.even z))).
  destruct (error_N_FLT radix2 (fmt_emin F) (fmt_prec F) (fmt_prec_gt_0 F)
              (fun z => negb (Z.even z)) x)
    as [eps [eta [Heps [Heta [_ Hrnd]]]]].
  rewrite Hrnd.
  replace (x * (1 + eps) + eta - x) with (x * eps + eta) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_mult.
  assert (Hu_eq : / 2 * bpow radix2 (- fmt_prec F + 1) = u_fmt F).
  { unfold u_fmt. change (/ 2) with (bpow radix2 (-1)).
    rewrite <- bpow_plus. f_equal. lia. }
  assert (Heta_eq : / 2 * bpow radix2 (fmt_emin F) = eta_fmt F).
  { unfold eta_fmt. change (/ 2) with (bpow radix2 (-1)).
    rewrite <- bpow_plus. f_equal. lia. }
  rewrite Hu_eq in Heps.
  rewrite Heta_eq in Heta.
  assert (Hmul : Rabs x * Rabs eps <= u_fmt F * Rabs x).
  { rewrite Rmult_comm. apply Rmult_le_compat_r; [apply Rabs_pos | exact Heps]. }
  lra.
Qed.

(** *** Parametric Binary Reduction Trees *)

Section ParametricReductionTree.
  Variable F : ieee_binary_fmt.

  Fixpoint fmt_sum_R (xs : list (fmt_float F)) : R :=
    match xs with
    | [] => 0
    | x :: rest => fmt_to_R F x + fmt_sum_R rest
    end.

  Fixpoint fmt_sum_R_abs (xs : list (fmt_float F)) : R :=
    match xs with
    | [] => 0
    | x :: rest => Rabs (fmt_to_R F x) + fmt_sum_R_abs rest
    end.

  Lemma fmt_sum_R_app : forall xs ys,
    fmt_sum_R (xs ++ ys) = fmt_sum_R xs + fmt_sum_R ys.
  Proof.
    induction xs as [|x rest IH]; intros ys; cbn; [lra|].
    rewrite IH. ring.
  Qed.

  Lemma fmt_sum_R_abs_app : forall xs ys,
    fmt_sum_R_abs (xs ++ ys) = fmt_sum_R_abs xs + fmt_sum_R_abs ys.
  Proof.
    induction xs as [|x rest IH]; intros ys; cbn; [lra|].
    rewrite IH. ring.
  Qed.

  Lemma fmt_sum_R_perm : forall xs ys,
    Permutation xs ys -> fmt_sum_R xs = fmt_sum_R ys.
  Proof.
    intros xs ys Hperm. induction Hperm; cbn; lra.
  Qed.

  Lemma fmt_sum_R_abs_perm : forall xs ys,
    Permutation xs ys -> fmt_sum_R_abs xs = fmt_sum_R_abs ys.
  Proof.
    intros xs ys Hperm. induction Hperm; cbn; lra.
  Qed.

  Lemma fmt_sum_R_abs_nonneg : forall xs, 0 <= fmt_sum_R_abs xs.
  Proof.
    induction xs as [|x rest IH]; cbn; [lra|].
    pose proof (Rabs_pos (fmt_to_R F x)). lra.
  Qed.

  Lemma fmt_sum_R_le_abs : forall xs, Rabs (fmt_sum_R xs) <= fmt_sum_R_abs xs.
  Proof.
    induction xs as [|x rest IH]; cbn.
    - rewrite Rabs_R0. lra.
    - eapply Rle_trans; [apply Rabs_triang | lra].
  Qed.

  Inductive fmt_red_tree : Type :=
  | FTLeaf (x : fmt_float F)
  | FTNode (l r : fmt_red_tree).

  Fixpoint ftree_eval (t : fmt_red_tree) : fmt_float F :=
    match t with
    | FTLeaf x => x
    | FTNode l r => fmt_add F (ftree_eval l) (ftree_eval r)
    end.

  Fixpoint ftree_leaves (t : fmt_red_tree) : list (fmt_float F) :=
    match t with
    | FTLeaf x => [x]
    | FTNode l r => ftree_leaves l ++ ftree_leaves r
    end.

  Fixpoint ftree_depth (t : fmt_red_tree) : nat :=
    match t with
    | FTLeaf _ => 0%nat
    | FTNode l r => S (Nat.max (ftree_depth l) (ftree_depth r))
    end.

  Fixpoint ftree_internal_nodes (t : fmt_red_tree) : nat :=
    match t with
    | FTLeaf _ => 0%nat
    | FTNode l r => S (ftree_internal_nodes l + ftree_internal_nodes r)
    end.

  Lemma ftree_leaves_length_succ : forall t,
    length (ftree_leaves t) = S (ftree_internal_nodes t).
  Proof.
    induction t as [x | l IHl r IHr]; cbn; [reflexivity|].
    rewrite length_app, IHl, IHr. lia.
  Qed.

  Lemma ftree_internal_nodes_eq : forall t,
    ftree_internal_nodes t = (length (ftree_leaves t) - 1)%nat.
  Proof.
    intro t. rewrite ftree_leaves_length_succ. lia.
  Qed.

  Lemma ftree_depth_le_internal_nodes : forall t,
    (ftree_depth t <= ftree_internal_nodes t)%nat.
  Proof.
    induction t as [x | l IHl r IHr]; cbn; lia.
  Qed.

  Definition fmt_tree_rec_bound (d m : nat) (S : R) : R :=
    ((1 + u_fmt F) ^ d - 1) * S + (1 + u_fmt F) ^ d * INR m * eta_fmt F.

  Lemma fmt_pow_ge_1 : forall d, 1 <= (1 + u_fmt F) ^ d.
  Proof.
    pose proof (u_fmt_pos F).
    induction d as [|d IH]; cbn [pow]; [lra | nra].
  Qed.

  Lemma fmt_pow_mono : forall d1 d2,
    (d1 <= d2)%nat -> (1 + u_fmt F) ^ d1 <= (1 + u_fmt F) ^ d2.
  Proof.
    intros d1 d2 Hle. pose proof (u_fmt_pos F).
    induction Hle as [|m Hle IH]; [lra|].
    cbn [pow]. pose proof (fmt_pow_ge_1 m). nra.
  Qed.

  Lemma fmt_tree_rec_bound_nonneg : forall d m S,
    0 <= S -> 0 <= fmt_tree_rec_bound d m S.
  Proof.
    intros d m S HS. unfold fmt_tree_rec_bound.
    pose proof (fmt_pow_ge_1 d).
    pose proof (pos_INR m).
    pose proof (eta_fmt_pos F).
    assert (0 <= (1 + u_fmt F) ^ d * INR m) by nra.
    nra.
  Qed.

  Lemma fmt_tree_rec_bound_mono : forall d1 d2 m1 m2 S1 S2,
    (d1 <= d2)%nat -> (m1 <= m2)%nat -> 0 <= S1 -> S1 <= S2 ->
    fmt_tree_rec_bound d1 m1 S1 <= fmt_tree_rec_bound d2 m2 S2.
  Proof.
    intros d1 d2 m1 m2 S1 S2 Hd Hm HS1 HS.
    unfold fmt_tree_rec_bound.
    pose proof (fmt_pow_mono d1 d2 Hd) as Hpow.
    pose proof (fmt_pow_ge_1 d1) as Hge1.
    pose proof (fmt_pow_ge_1 d2) as Hge2.
    pose proof (le_INR m1 m2 Hm) as Hminr.
    pose proof (pos_INR m1) as Hm1.
    pose proof (eta_fmt_pos F) as Heta.
    assert (H1 : ((1 + u_fmt F) ^ d1 - 1) * S1 <= ((1 + u_fmt F) ^ d2 - 1) * S2) by nra.
    assert (H2 : (1 + u_fmt F) ^ d1 * INR m1 * eta_fmt F <=
                 (1 + u_fmt F) ^ d2 * INR m2 * eta_fmt F).
    { apply Rmult_le_compat_r; [lra|]. nra. }
    lra.
  Qed.

  Lemma fmt_tree_rec_le_envelope : forall d m S,
    0 <= S ->
    INR d * u_fmt F < 1 ->
    fmt_tree_rec_bound d m S <= fmt_red_envelope F d m S.
  Proof.
    intros d m S HS Hdu.
    unfold fmt_tree_rec_bound, fmt_red_envelope, gamma_fmt.
    pose proof (u_fmt_pos F) as Hu.
    pose proof (eta_fmt_pos F) as Heta.
    pose proof (pos_INR m) as Hm.
    pose proof (higham_pow_bound d (u_fmt F) (Rlt_le _ _ Hu)) as Hpow.
    assert (Hden : 0 < 1 - INR d * u_fmt F) by lra.
    assert (H1 : (1 + u_fmt F) ^ d - 1 <= (INR d * u_fmt F) / (1 - INR d * u_fmt F)).
    { apply Rmult_le_reg_r with (r := 1 - INR d * u_fmt F); [exact Hden|].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra. }
    assert (H2 : (1 + u_fmt F) ^ d <= / (1 - INR d * u_fmt F)).
    { apply Rmult_le_reg_r with (r := 1 - INR d * u_fmt F); [exact Hden|].
      rewrite Rinv_l by lra. lra. }
    assert (Hterm1 : ((1 + u_fmt F) ^ d - 1) * S <=
                     (INR d * u_fmt F) / (1 - INR d * u_fmt F) * S) by nra.
    assert (Hterm2 : (1 + u_fmt F) ^ d * INR m * eta_fmt F <=
                     INR m / (1 - INR d * u_fmt F) * eta_fmt F).
    { unfold Rdiv.
      replace (INR m * / (1 - INR d * u_fmt F) * eta_fmt F)
        with (/ (1 - INR d * u_fmt F) * INR m * eta_fmt F) by ring.
      apply Rmult_le_compat_r; [lra|].
      apply Rmult_le_compat_r; [exact Hm | exact H2]. }
    lra.
  Qed.

  (** Core inductive Higham theorem for ANY binary reduction tree in format [F]
      with tight no-overflow guard [Sabs + fmt_tree_rec_bound d m Sabs <= fmax_fmt F]. *)
  Theorem fmt_red_tree_rec_bound : forall t,
    Forall (fun x => fmt_is_finite F x = true) (ftree_leaves t) ->
    let Sabs := fmt_sum_R_abs (ftree_leaves t) in
    let d := ftree_depth t in
    let m := ftree_internal_nodes t in
    Sabs + fmt_tree_rec_bound d m Sabs <= fmax_fmt F ->
    fmt_is_finite F (ftree_eval t) = true /\
    Rabs (fmt_to_R F (ftree_eval t)) <= Sabs + fmt_tree_rec_bound d m Sabs /\
    Rabs (fmt_to_R F (ftree_eval t) - fmt_sum_R (ftree_leaves t)) <=
      fmt_tree_rec_bound d m Sabs.
  Proof.
    induction t as [x | l IHl r IHr]; intros Hfin Sabs d m Hnoov.
    - cbn [ftree_eval ftree_leaves ftree_depth ftree_internal_nodes fmt_sum_R] in *.
      inversion Hfin as [|? ? Hx _]; subst.
      assert (Hrec0 : 0 <= fmt_tree_rec_bound 0 0 Sabs).
      { apply fmt_tree_rec_bound_nonneg. apply fmt_sum_R_abs_nonneg. }
      repeat split.
      + exact Hx.
      + unfold Sabs, d, m, fmt_tree_rec_bound. cbn. lra.
      + unfold Sabs, d, m, fmt_tree_rec_bound. cbn.
        replace (fmt_to_R F x - (fmt_to_R F x + 0)) with 0 by ring.
        rewrite Rabs_R0. lra.
    - cbn [ftree_leaves] in Hfin.
      apply Forall_app in Hfin as [Hfin_l Hfin_r].
      set (Sl := fmt_sum_R_abs (ftree_leaves l)).
      set (Sr := fmt_sum_R_abs (ftree_leaves r)).
      set (dl := ftree_depth l).
      set (dr := ftree_depth r).
      set (ml := ftree_internal_nodes l).
      set (mr := ftree_internal_nodes r).
      assert (HS_eq : Sabs = Sl + Sr) by (unfold Sabs, Sl, Sr; cbn; apply fmt_sum_R_abs_app).
      assert (HSl_nonneg : 0 <= Sl) by apply fmt_sum_R_abs_nonneg.
      assert (HSr_nonneg : 0 <= Sr) by apply fmt_sum_R_abs_nonneg.
      assert (Hd_eq : d = S (Nat.max dl dr)) by reflexivity.
      assert (Hm_eq : m = S (ml + mr)) by reflexivity.
      pose proof (u_fmt_pos F) as Hu.
      pose proof (eta_fmt_pos F) as Heta.
      assert (Hnoov_l : Sl + fmt_tree_rec_bound dl ml Sl <= fmax_fmt F).
      { assert (Hmon : fmt_tree_rec_bound dl ml Sl <= fmt_tree_rec_bound d m Sabs).
        { apply fmt_tree_rec_bound_mono; [lia | lia | exact HSl_nonneg | lra]. }
        lra. }
      assert (Hnoov_r : Sr + fmt_tree_rec_bound dr mr Sr <= fmax_fmt F).
      { assert (Hmon : fmt_tree_rec_bound dr mr Sr <= fmt_tree_rec_bound d m Sabs).
        { apply fmt_tree_rec_bound_mono; [lia | lia | exact HSr_nonneg | lra]. }
        lra. }
      destruct (IHl Hfin_l Hnoov_l) as [Hvl [_ Herr_l]].
      destruct (IHr Hfin_r Hnoov_r) as [Hvr [_ Herr_r]].
      fold Sl dl ml in Herr_l.
      fold Sr dr mr in Herr_r.
      set (dmax := Nat.max dl dr).
      assert (Herr_l' : Rabs (fmt_to_R F (ftree_eval l) - fmt_sum_R (ftree_leaves l)) <=
                        fmt_tree_rec_bound dmax ml Sl).
      { eapply Rle_trans; [exact Herr_l|].
        apply fmt_tree_rec_bound_mono; [lia | lia | exact HSl_nonneg | lra]. }
      assert (Herr_r' : Rabs (fmt_to_R F (ftree_eval r) - fmt_sum_R (ftree_leaves r)) <=
                        fmt_tree_rec_bound dmax mr Sr).
      { eapply Rle_trans; [exact Herr_r|].
        apply fmt_tree_rec_bound_mono; [lia | lia | exact HSr_nonneg | lra]. }
      set (s := fmt_to_R F (ftree_eval l) + fmt_to_R F (ftree_eval r)).
      set (E := fmt_sum_R (ftree_leaves l) + fmt_sum_R (ftree_leaves r)).
      assert (HE_eq : fmt_sum_R (ftree_leaves (FTNode l r)) = E)
        by (cbn; apply fmt_sum_R_app).
      assert (Hsum_err : Rabs (s - E) <= fmt_tree_rec_bound dmax (ml + mr) Sabs).
      { replace (s - E) with ((fmt_to_R F (ftree_eval l) - fmt_sum_R (ftree_leaves l)) +
                              (fmt_to_R F (ftree_eval r) - fmt_sum_R (ftree_leaves r)))
          by (unfold s, E; ring).
        eapply Rle_trans; [apply Rabs_triang|].
        eapply Rle_trans; [apply Rplus_le_compat; [exact Herr_l' | exact Herr_r']|].
        unfold fmt_tree_rec_bound. rewrite plus_INR, HS_eq. lra. }
      assert (Habs_E : Rabs E <= Sabs).
      { unfold E. eapply Rle_trans; [apply Rabs_triang|].
        pose proof (fmt_sum_R_le_abs (ftree_leaves l)).
        pose proof (fmt_sum_R_le_abs (ftree_leaves r)).
        fold Sl in H. fold Sr in H0. lra. }
      assert (Habs_s : Rabs s <= Sabs + fmt_tree_rec_bound dmax (ml + mr) Sabs).
      { replace s with ((s - E) + E) by ring.
        eapply Rle_trans; [apply Rabs_triang | lra]. }
      set (rnd := round radix2 (SpecFloat.fexp (fmt_prec F) (fmt_emax F))
                    (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) s).
      pose proof (fmt_round_error F s) as Hrnd_err.
      fold rnd in Hrnd_err.
      assert (Hstep_alg :
        u_fmt F * (Sabs + fmt_tree_rec_bound dmax (ml + mr) Sabs) + eta_fmt F +
        fmt_tree_rec_bound dmax (ml + mr) Sabs <= fmt_tree_rec_bound d m Sabs).
      { rewrite Hd_eq, Hm_eq. fold dmax. unfold fmt_tree_rec_bound.
        cbn [pow]. rewrite S_INR.
        pose proof (fmt_pow_ge_1 dmax).
        assert (H1u : 1 <= (1 + u_fmt F) * (1 + u_fmt F) ^ dmax) by nra.
        assert (Hdiff :
          (((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * Sabs +
           (1 + u_fmt F) * (1 + u_fmt F) ^ dmax * (INR (ml + mr) + 1) * eta_fmt F) -
          (u_fmt F * (Sabs + (((1 + u_fmt F) ^ dmax - 1) * Sabs +
                              (1 + u_fmt F) ^ dmax * INR (ml + mr) * eta_fmt F)) +
           eta_fmt F + (((1 + u_fmt F) ^ dmax - 1) * Sabs +
                        (1 + u_fmt F) ^ dmax * INR (ml + mr) * eta_fmt F)) =
          ((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * eta_fmt F) by ring.
        assert (Hpos : 0 <= ((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * eta_fmt F) by nra.
        lra. }
      assert (Hrnd_abs_bound : Rabs rnd <= Sabs + fmt_tree_rec_bound d m Sabs).
      { assert (Htri : Rabs rnd <= Rabs s + Rabs (rnd - s)).
        { replace rnd with (s + (rnd - s)) at 1 by ring. apply Rabs_triang. }
        nra. }
      assert (Hrnd_lt_emax : Rabs rnd < bpow radix2 (fmt_emax F)).
      { pose proof (fmax_fmt_lt_bpow_emax F). lra. }
      pose proof (Binary.Bplus_correct (fmt_prec F) (fmt_emax F)
                    (fmt_prec_gt_0 F) (fmt_prec_lt_emax F)
                    (fun _ _ => fmt_qnan F) BinarySingleNaN.mode_NE
                    (ftree_eval l) (ftree_eval r) Hvl Hvr) as Hbp.
      fold (fmt_to_R F) in Hbp. fold s in Hbp. fold rnd in Hbp.
      rewrite Rlt_bool_true in Hbp by exact Hrnd_lt_emax.
      destruct Hbp as [Hb2r [Hbfin _]].
      assert (Heval_eq : fmt_to_R F (ftree_eval (FTNode l r)) = rnd).
      { change (fmt_to_R F (ftree_eval (FTNode l r)))
          with (Binary.B2R (fmt_prec F) (fmt_emax F)
                  (Binary.Bplus (fmt_prec F) (fmt_emax F) (fmt_prec_gt_0 F) (fmt_prec_lt_emax F)
                    (fun _ _ => fmt_qnan F) BinarySingleNaN.mode_NE
                    (ftree_eval l) (ftree_eval r))).
        rewrite Hb2r. reflexivity. }
      repeat split.
      + exact Hbfin.
      + rewrite Heval_eq. exact Hrnd_abs_bound.
      + rewrite HE_eq, Heval_eq.
        replace (rnd - E) with ((rnd - s) + (s - E)) by ring.
        eapply Rle_trans; [apply Rabs_triang | nra].
  Qed.

  (** Unified depth-[d_cap] Higham envelope for ANY binary reduction tree whose
      leaves are a permutation of [xs], with explicit [fmax_fmt F] no-overflow
      guard [(1 + gamma_fmt F d_cap) * S + (INR (W - 1) / (1 - INR d_cap * u_fmt F)) * eta_fmt F <= fmax_fmt F]. *)
  Theorem fmt_red_tree_depth_envelope :
    forall (xs : list (fmt_float F)) (t : fmt_red_tree) (d_cap : nat),
      Permutation xs (ftree_leaves t) ->
      Forall (fun x => fmt_is_finite F x = true) xs ->
      (ftree_depth t <= d_cap)%nat ->
      let W := length xs in
      let S := fmt_sum_R_abs xs in
      INR d_cap * u_fmt F < 1 ->
      (1 + gamma_fmt F d_cap) * S +
        (INR (W - 1)%nat / (1 - INR d_cap * u_fmt F)) * eta_fmt F <= fmax_fmt F ->
      fmt_is_finite F (ftree_eval t) = true /\
      Rabs (fmt_to_R F (ftree_eval t)) <=
        (1 + gamma_fmt F d_cap) * S +
        (INR (W - 1)%nat / (1 - INR d_cap * u_fmt F)) * eta_fmt F /\
      Rabs (fmt_to_R F (ftree_eval t) - fmt_sum_R xs) <=
        fmt_red_envelope F d_cap (W - 1)%nat S.
  Proof.
    intros xs t d_cap Hperm Hfin Hdcap W S Hdu Hnoov.
    assert (Hfin_t : Forall (fun x => fmt_is_finite F x = true) (ftree_leaves t))
      by (eapply Permutation_Forall; eassumption).
    assert (Hlen : length (ftree_leaves t) = W)
      by (unfold W; symmetry; apply Permutation_length; exact Hperm).
    assert (Hm : ftree_internal_nodes t = (W - 1)%nat)
      by (rewrite ftree_internal_nodes_eq, Hlen; reflexivity).
    assert (HS_eq : fmt_sum_R_abs (ftree_leaves t) = S)
      by (unfold S; symmetry; apply fmt_sum_R_abs_perm; exact Hperm).
    assert (HS_nonneg : 0 <= S) by (unfold S; apply fmt_sum_R_abs_nonneg).
    assert (Hrec_le : fmt_tree_rec_bound (ftree_depth t) (ftree_internal_nodes t) S <=
                      fmt_red_envelope F d_cap (W - 1)%nat S).
    { rewrite Hm.
      eapply Rle_trans;
        [apply fmt_tree_rec_bound_mono with (d2 := d_cap) (m2 := (W - 1)%nat) (S2 := S);
         [exact Hdcap | lia | exact HS_nonneg | lra]|].
      apply fmt_tree_rec_le_envelope; assumption. }
    assert (Henv_eq : S + fmt_red_envelope F d_cap (W - 1)%nat S =
                      (1 + gamma_fmt F d_cap) * S +
                      (INR (W - 1)%nat / (1 - INR d_cap * u_fmt F)) * eta_fmt F).
    { unfold fmt_red_envelope. ring. }
    destruct (fmt_red_tree_rec_bound t Hfin_t) as [Hft [Habs Herr]].
    - rewrite HS_eq. lra.
    - repeat split.
      + exact Hft.
      + rewrite HS_eq in Habs. lra.
      + rewrite (fmt_sum_R_perm xs (ftree_leaves t) Hperm).
        rewrite HS_eq in Herr.
        eapply Rle_trans; [exact Herr | exact Hrec_le].
  Qed.

  (** Canonical left-to-right sequential tree matching sequential / ring reduction. *)
  Fixpoint build_seq_tree_aux (acc : fmt_red_tree) (xs : list (fmt_float F)) : fmt_red_tree :=
    match xs with
    | [] => acc
    | x :: rest => build_seq_tree_aux (FTNode acc (FTLeaf x)) rest
    end.

  Lemma build_seq_tree_aux_leaves : forall xs acc,
    ftree_leaves (build_seq_tree_aux acc xs) = ftree_leaves acc ++ xs.
  Proof.
    induction xs as [|x rest IH]; intros acc; cbn.
    - rewrite app_nil_r. reflexivity.
    - rewrite IH. cbn. rewrite <- app_assoc. reflexivity.
  Qed.

  Lemma build_seq_tree_aux_depth : forall xs acc,
    ftree_depth (build_seq_tree_aux acc xs) = (ftree_depth acc + length xs)%nat.
  Proof.
    induction xs as [|x rest IH]; intros acc; cbn; [lia|].
    rewrite IH. cbn. lia.
  Qed.

  Definition build_seq_tree (xs : list (fmt_float F)) : fmt_red_tree :=
    match xs with
    | [] => FTLeaf (fmt_zero F)
    | x0 :: rest => build_seq_tree_aux (FTLeaf x0) rest
    end.

  Lemma build_seq_tree_spec : forall xs,
    (1 <= length xs)%nat ->
    ftree_leaves (build_seq_tree xs) = xs /\
    ftree_depth (build_seq_tree xs) = (length xs - 1)%nat.
  Proof.
    intros [|x0 rest] Hlen; [cbn in Hlen; lia|].
    cbn [build_seq_tree length].
    rewrite build_seq_tree_aux_leaves, build_seq_tree_aux_depth.
    cbn. split; [reflexivity | lia].
  Qed.

  (** *** Abstract FTZ-Mode Binary Reduction Tree Envelope

      Covers GPU hardware FTZ arithmetic (e.g., [add.rn.ftz.f16], [add.rn.ftz.bf16])
      where every floating-point addition flushes subnormal results to zero and
      therefore satisfies [|add_ftz a b - (a + b)| <= u_fmt F * |a + b| + ftz_fmt F]. *)
  Inductive real_red_tree : Type :=
  | RTLeaf (x : R)
  | RTNode (l r : real_red_tree).

  Fixpoint rtree_eval (add_op : R -> R -> R) (t : real_red_tree) : R :=
    match t with
    | RTLeaf x => x
    | RTNode l r => add_op (rtree_eval add_op l) (rtree_eval add_op r)
    end.

  Fixpoint rtree_leaves (t : real_red_tree) : list R :=
    match t with
    | RTLeaf x => [x]
    | RTNode l r => rtree_leaves l ++ rtree_leaves r
    end.

  Fixpoint rtree_depth (t : real_red_tree) : nat :=
    match t with
    | RTLeaf _ => 0%nat
    | RTNode l r => S (Nat.max (rtree_depth l) (rtree_depth r))
    end.

  Fixpoint rtree_internal_nodes (t : real_red_tree) : nat :=
    match t with
    | RTLeaf _ => 0%nat
    | RTNode l r => S (rtree_internal_nodes l + rtree_internal_nodes r)
    end.

  Lemma rtree_leaves_length_succ : forall t,
    length (rtree_leaves t) = S (rtree_internal_nodes t).
  Proof.
    induction t as [x | l IHl r IHr]; cbn; [reflexivity|].
    rewrite length_app, IHl, IHr. lia.
  Qed.

  Lemma rtree_internal_nodes_eq : forall t,
    rtree_internal_nodes t = (length (rtree_leaves t) - 1)%nat.
  Proof.
    intro t. rewrite rtree_leaves_length_succ. lia.
  Qed.

  Definition fmt_tree_ftz_rec_bound (d m : nat) (S : R) : R :=
    ((1 + u_fmt F) ^ d - 1) * S + (1 + u_fmt F) ^ d * INR m * ftz_fmt F.

  Lemma fmt_tree_ftz_rec_bound_nonneg : forall d m S,
    0 <= S -> 0 <= fmt_tree_ftz_rec_bound d m S.
  Proof.
    intros d m S HS. unfold fmt_tree_ftz_rec_bound.
    pose proof (fmt_pow_ge_1 d). pose proof (pos_INR m). pose proof (ftz_fmt_pos F).
    assert (0 <= (1 + u_fmt F) ^ d * INR m) by nra. nra.
  Qed.

  Lemma fmt_tree_ftz_rec_bound_mono : forall d1 d2 m1 m2 S1 S2,
    (d1 <= d2)%nat -> (m1 <= m2)%nat -> 0 <= S1 -> S1 <= S2 ->
    fmt_tree_ftz_rec_bound d1 m1 S1 <= fmt_tree_ftz_rec_bound d2 m2 S2.
  Proof.
    intros d1 d2 m1 m2 S1 S2 Hd Hm HS1 HS.
    unfold fmt_tree_ftz_rec_bound.
    pose proof (fmt_pow_mono d1 d2 Hd) as Hpow.
    pose proof (fmt_pow_ge_1 d1) as Hge1.
    pose proof (fmt_pow_ge_1 d2) as Hge2.
    pose proof (le_INR m1 m2 Hm) as Hminr.
    pose proof (pos_INR m1) as Hm1.
    pose proof (ftz_fmt_pos F) as Hftz.
    assert (H1 : ((1 + u_fmt F) ^ d1 - 1) * S1 <= ((1 + u_fmt F) ^ d2 - 1) * S2) by nra.
    assert (H2 : (1 + u_fmt F) ^ d1 * INR m1 * ftz_fmt F <=
                 (1 + u_fmt F) ^ d2 * INR m2 * ftz_fmt F).
    { apply Rmult_le_compat_r; [lra|]. nra. }
    lra.
  Qed.

  Lemma fmt_tree_ftz_rec_le_envelope : forall d m S,
    0 <= S ->
    INR d * u_fmt F < 1 ->
    fmt_tree_ftz_rec_bound d m S <= fmt_red_envelope_ftz F d m S.
  Proof.
    intros d m S HS Hdu.
    unfold fmt_tree_ftz_rec_bound, fmt_red_envelope_ftz, gamma_fmt.
    pose proof (u_fmt_pos F) as Hu.
    pose proof (ftz_fmt_pos F) as Hftz.
    pose proof (pos_INR m) as Hm.
    pose proof (higham_pow_bound d (u_fmt F) (Rlt_le _ _ Hu)) as Hpow.
    assert (Hden : 0 < 1 - INR d * u_fmt F) by lra.
    assert (H1 : (1 + u_fmt F) ^ d - 1 <= (INR d * u_fmt F) / (1 - INR d * u_fmt F)).
    { apply Rmult_le_reg_r with (r := 1 - INR d * u_fmt F); [exact Hden|].
      unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra. }
    assert (H2 : (1 + u_fmt F) ^ d <= / (1 - INR d * u_fmt F)).
    { apply Rmult_le_reg_r with (r := 1 - INR d * u_fmt F); [exact Hden|].
      rewrite Rinv_l by lra. lra. }
    assert (Hterm1 : ((1 + u_fmt F) ^ d - 1) * S <=
                     (INR d * u_fmt F) / (1 - INR d * u_fmt F) * S) by nra.
    assert (Hterm2 : (1 + u_fmt F) ^ d * INR m * ftz_fmt F <=
                     INR m / (1 - INR d * u_fmt F) * ftz_fmt F).
    { unfold Rdiv.
      replace (INR m * / (1 - INR d * u_fmt F) * ftz_fmt F)
        with (/ (1 - INR d * u_fmt F) * INR m * ftz_fmt F) by ring.
      apply Rmult_le_compat_r; [lra|].
      apply Rmult_le_compat_r; [exact Hm | exact H2]. }
    lra.
  Qed.

  Lemma sum_list_R_app_local : forall xs ys,
    sum_list_R (xs ++ ys) = sum_list_R xs + sum_list_R ys.
  Proof.
    induction xs as [|x rest IH]; intros ys; cbn; [lra | rewrite IH; ring].
  Qed.

  Lemma sum_list_R_abs_app_local : forall xs ys,
    sum_list_R_abs (xs ++ ys) = sum_list_R_abs xs + sum_list_R_abs ys.
  Proof.
    induction xs as [|x rest IH]; intros ys; cbn; [lra | rewrite IH; ring].
  Qed.

  Lemma sum_list_R_perm_local : forall xs ys,
    Permutation xs ys -> sum_list_R xs = sum_list_R ys.
  Proof.
    intros xs ys Hperm. induction Hperm; cbn; lra.
  Qed.

  Lemma sum_list_R_abs_perm_local : forall xs ys,
    Permutation xs ys -> sum_list_R_abs xs = sum_list_R_abs ys.
  Proof.
    intros xs ys Hperm. induction Hperm; cbn; lra.
  Qed.

  Lemma sum_list_R_abs_nonneg_local : forall xs, 0 <= sum_list_R_abs xs.
  Proof.
    induction xs as [|x rest IH]; cbn; [lra|].
    pose proof (Rabs_pos x). lra.
  Qed.

  Lemma sum_list_R_le_abs_local : forall xs, Rabs (sum_list_R xs) <= sum_list_R_abs xs.
  Proof.
    induction xs as [|x rest IH]; cbn.
    - rewrite Rabs_R0. lra.
    - eapply Rle_trans; [apply Rabs_triang | lra].
  Qed.

  Theorem fmt_ftz_tree_rec_bound :
    forall (add_ftz : R -> R -> R) (t : real_red_tree),
      (forall a b, Rabs (add_ftz a b - (a + b)) <= u_fmt F * Rabs (a + b) + ftz_fmt F) ->
      let Sabs := sum_list_R_abs (rtree_leaves t) in
      let d := rtree_depth t in
      let m := rtree_internal_nodes t in
      Rabs (rtree_eval add_ftz t) <= Sabs + fmt_tree_ftz_rec_bound d m Sabs /\
      Rabs (rtree_eval add_ftz t - sum_list_R (rtree_leaves t)) <=
        fmt_tree_ftz_rec_bound d m Sabs.
  Proof.
    intros add_ftz t Hadd.
    induction t as [x | l IHl r IHr]; intros Sabs d m.
    - cbn [rtree_eval rtree_leaves rtree_depth rtree_internal_nodes sum_list_R] in *.
      assert (Hrec0 : 0 <= fmt_tree_ftz_rec_bound 0 0 Sabs)
        by (apply fmt_tree_ftz_rec_bound_nonneg; apply sum_list_R_abs_nonneg_local).
      split.
      + unfold Sabs, d, m, fmt_tree_ftz_rec_bound. cbn. lra.
      + unfold Sabs, d, m, fmt_tree_ftz_rec_bound. cbn.
        replace (x - (x + 0)) with 0 by ring. rewrite Rabs_R0. lra.
    - set (Sl := sum_list_R_abs (rtree_leaves l)).
      set (Sr := sum_list_R_abs (rtree_leaves r)).
      set (dl := rtree_depth l).
      set (dr := rtree_depth r).
      set (ml := rtree_internal_nodes l).
      set (mr := rtree_internal_nodes r).
      assert (HS_eq : Sabs = Sl + Sr) by (unfold Sabs, Sl, Sr; cbn; apply sum_list_R_abs_app_local).
      assert (HSl_nonneg : 0 <= Sl) by apply sum_list_R_abs_nonneg_local.
      assert (HSr_nonneg : 0 <= Sr) by apply sum_list_R_abs_nonneg_local.
      destruct IHl as [_ Herr_l]. destruct IHr as [_ Herr_r].
      fold Sl dl ml in Herr_l. fold Sr dr mr in Herr_r.
      set (dmax := Nat.max dl dr).
      assert (Herr_l' : Rabs (rtree_eval add_ftz l - sum_list_R (rtree_leaves l)) <=
                        fmt_tree_ftz_rec_bound dmax ml Sl).
      { eapply Rle_trans; [exact Herr_l|].
        apply fmt_tree_ftz_rec_bound_mono; [lia | lia | exact HSl_nonneg | lra]. }
      assert (Herr_r' : Rabs (rtree_eval add_ftz r - sum_list_R (rtree_leaves r)) <=
                        fmt_tree_ftz_rec_bound dmax mr Sr).
      { eapply Rle_trans; [exact Herr_r|].
        apply fmt_tree_ftz_rec_bound_mono; [lia | lia | exact HSr_nonneg | lra]. }
      set (s := rtree_eval add_ftz l + rtree_eval add_ftz r).
      set (E := sum_list_R (rtree_leaves l) + sum_list_R (rtree_leaves r)).
      assert (HE_eq : sum_list_R (rtree_leaves (RTNode l r)) = E)
        by (cbn; apply sum_list_R_app_local).
      assert (Hsum_err : Rabs (s - E) <= fmt_tree_ftz_rec_bound dmax (ml + mr) Sabs).
      { replace (s - E) with ((rtree_eval add_ftz l - sum_list_R (rtree_leaves l)) +
                              (rtree_eval add_ftz r - sum_list_R (rtree_leaves r)))
          by (unfold s, E; ring).
        eapply Rle_trans; [apply Rabs_triang|].
        eapply Rle_trans; [apply Rplus_le_compat; [exact Herr_l' | exact Herr_r']|].
        unfold fmt_tree_ftz_rec_bound. rewrite plus_INR, HS_eq. lra. }
      assert (Habs_E : Rabs E <= Sabs).
      { unfold E. eapply Rle_trans; [apply Rabs_triang|].
        pose proof (sum_list_R_le_abs_local (rtree_leaves l)).
        pose proof (sum_list_R_le_abs_local (rtree_leaves r)).
        fold Sl in H. fold Sr in H0. lra. }
      assert (Habs_s : Rabs s <= Sabs + fmt_tree_ftz_rec_bound dmax (ml + mr) Sabs).
      { replace s with ((s - E) + E) by ring.
        eapply Rle_trans; [apply Rabs_triang | lra]. }
      pose proof (Hadd (rtree_eval add_ftz l) (rtree_eval add_ftz r)) as Hstep_err.
      fold s in Hstep_err.
      pose proof (u_fmt_pos F) as Hu.
      pose proof (ftz_fmt_pos F) as Hftz.
      assert (Hstep_alg :
        u_fmt F * (Sabs + fmt_tree_ftz_rec_bound dmax (ml + mr) Sabs) + ftz_fmt F +
        fmt_tree_ftz_rec_bound dmax (ml + mr) Sabs <= fmt_tree_ftz_rec_bound d m Sabs).
      { change d with (S dmax). change m with (S (ml + mr)).
        unfold fmt_tree_ftz_rec_bound. cbn [pow]. rewrite S_INR.
        pose proof (fmt_pow_ge_1 dmax).
        assert (H1u : 1 <= (1 + u_fmt F) * (1 + u_fmt F) ^ dmax) by nra.
        assert (Hdiff :
          (((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * Sabs +
           (1 + u_fmt F) * (1 + u_fmt F) ^ dmax * (INR (ml + mr) + 1) * ftz_fmt F) -
          (u_fmt F * (Sabs + (((1 + u_fmt F) ^ dmax - 1) * Sabs +
                              (1 + u_fmt F) ^ dmax * INR (ml + mr) * ftz_fmt F)) +
           ftz_fmt F + (((1 + u_fmt F) ^ dmax - 1) * Sabs +
                        (1 + u_fmt F) ^ dmax * INR (ml + mr) * ftz_fmt F)) =
          ((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * ftz_fmt F) by ring.
        assert (Hpos : 0 <= ((1 + u_fmt F) * (1 + u_fmt F) ^ dmax - 1) * ftz_fmt F) by nra.
        lra. }
      cbn [rtree_eval]. rewrite HE_eq.
      split.
      + assert (Htri : Rabs (add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r)) <=
                       Rabs s + Rabs (add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r) - s)).
        { replace (add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r))
            with (s + (add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r) - s)) at 1 by ring.
          apply Rabs_triang. }
        nra.
      + replace (add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r) - E)
          with ((add_ftz (rtree_eval add_ftz l) (rtree_eval add_ftz r) - s) + (s - E)) by ring.
        eapply Rle_trans; [apply Rabs_triang | nra].
  Qed.

  Theorem fmt_red_tree_ftz_envelope :
    forall (add_ftz : R -> R -> R) (xs : list R) (t : real_red_tree) (d_cap : nat),
      (forall a b, Rabs (add_ftz a b - (a + b)) <= u_fmt F * Rabs (a + b) + ftz_fmt F) ->
      Permutation xs (rtree_leaves t) ->
      (rtree_depth t <= d_cap)%nat ->
      let W := length xs in
      let S := sum_list_R_abs xs in
      INR d_cap * u_fmt F < 1 ->
      Rabs (rtree_eval add_ftz t) <=
        (1 + gamma_fmt F d_cap) * S +
        (INR (W - 1)%nat / (1 - INR d_cap * u_fmt F)) * ftz_fmt F /\
      Rabs (rtree_eval add_ftz t - sum_list_R xs) <=
        fmt_red_envelope_ftz F d_cap (W - 1)%nat S.
  Proof.
    intros add_ftz xs t d_cap Hadd Hperm Hdcap W S Hdu.
    assert (Hlen : length (rtree_leaves t) = W)
      by (unfold W; symmetry; apply Permutation_length; exact Hperm).
    assert (Hm : rtree_internal_nodes t = (W - 1)%nat)
      by (rewrite rtree_internal_nodes_eq, Hlen; reflexivity).
    assert (HS_eq : sum_list_R_abs (rtree_leaves t) = S)
      by (unfold S; symmetry; apply sum_list_R_abs_perm_local; exact Hperm).
    assert (HS_nonneg : 0 <= S) by (unfold S; apply sum_list_R_abs_nonneg_local).
    assert (Hrec_le : fmt_tree_ftz_rec_bound (rtree_depth t) (rtree_internal_nodes t) S <=
                      fmt_red_envelope_ftz F d_cap (W - 1)%nat S).
    { rewrite Hm.
      eapply Rle_trans;
        [apply fmt_tree_ftz_rec_bound_mono with (d2 := d_cap) (m2 := (W - 1)%nat) (S2 := S);
         [exact Hdcap | lia | exact HS_nonneg | lra]|].
      apply fmt_tree_ftz_rec_le_envelope; assumption. }
    destruct (fmt_ftz_tree_rec_bound add_ftz t Hadd) as [Habs Herr].
    rewrite HS_eq in Habs, Herr.
    rewrite (sum_list_R_perm_local xs (rtree_leaves t) Hperm).
    unfold fmt_red_envelope_ftz in Hrec_le |- *.
    split; lra.
  Qed.

End ParametricReductionTree.

(** *** Exact Widening to FP32 and RNE Narrowing from FP32 *)

Definition fmt_to_f32 (F : ieee_binary_fmt) (x : fmt_float F) : f32 :=
  match x with
  | Binary.B754_zero _ _ s => Binary.B754_zero 24 128 s
  | Binary.B754_infinity _ _ s => Binary.B754_infinity 24 128 s
  | Binary.B754_nan _ _ _ _ _ => proj1_sig f32_qnan
  | Binary.B754_finite _ _ s m e _ =>
      Binary.binary_normalize 24 128 f32_prec_gt_0 f32_prec_lt_emax
        BinarySingleNaN.mode_NE (cond_Zopp s (Z.pos m)) e s
  end.

Definition f32_to_fmt (F : ieee_binary_fmt) (x : f32) : fmt_float F :=
  match x with
  | Binary.B754_zero _ _ s => Binary.B754_zero (fmt_prec F) (fmt_emax F) s
  | Binary.B754_infinity _ _ s => Binary.B754_infinity (fmt_prec F) (fmt_emax F) s
  | Binary.B754_nan _ _ _ _ _ => proj1_sig (fmt_qnan F)
  | Binary.B754_finite _ _ s m e _ =>
      Binary.binary_normalize (fmt_prec F) (fmt_emax F)
        (fmt_prec_gt_0 F) (fmt_prec_lt_emax F)
        BinarySingleNaN.mode_NE (cond_Zopp s (Z.pos m)) e s
  end.

Lemma fmt_to_f32_exact : forall (F : ieee_binary_fmt) (x : fmt_float F),
  (fmt_prec F <= 24)%Z ->
  (fmt_emax F <= 128)%Z ->
  (-149 <= fmt_emin F)%Z ->
  fmt_is_finite F x = true ->
  f32_is_finite (fmt_to_f32 F x) = true /\
  f32_to_R (fmt_to_f32 F x) = fmt_to_R F x.
Proof.
  intros F x Hprec Hemax Hemin Hfin.
  destruct x as [s | s | s pl Hpl | s m e Hbounded]; try discriminate.
  - split; reflexivity.
  - cbn [fmt_to_f32].
    pose proof (Binary.binary_normalize_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax
                  BinarySingleNaN.mode_NE (cond_Zopp s (Z.pos m)) e s) as Hbn.
    set (v := F2R (Float radix2 (cond_Zopp s (Z.pos m)) e)).
    assert (Hv_eq : v = fmt_to_R F (Binary.B754_finite (fmt_prec F) (fmt_emax F) s m e Hbounded))
      by reflexivity.
    assert (HgenF : Generic_fmt.generic_format radix2 (SpecFloat.fexp (fmt_prec F) (fmt_emax F)) v).
    { rewrite Hv_eq. apply Binary.generic_format_B2R. }
    assert (Hgen32 : Generic_fmt.generic_format radix2 (SpecFloat.fexp 24 128) v).
    { eapply Generic_fmt.generic_inclusion_mag; [|exact HgenF].
      intros _. unfold SpecFloat.fexp, SpecFloat.emin, FLT_exp.
      unfold fmt_emin in Hemin. lia. }
    assert (Hrnd : round radix2 (SpecFloat.fexp 24 128)
                     (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) v = v).
    { apply Generic_fmt.round_generic; [typeclasses eauto | exact Hgen32]. }
    fold v in Hbn. rewrite Hrnd in Hbn.
    assert (Hlt : Rabs v < bpow radix2 128).
    { rewrite Hv_eq.
      eapply Rlt_le_trans; [apply Binary.abs_B2R_lt_emax|].
      apply bpow_le. exact Hemax. }
    rewrite Rlt_bool_true in Hbn by exact Hlt.
    destruct Hbn as [Hb2r [Hbfin _]].
    split; [exact Hbfin | rewrite <- Hv_eq; exact Hb2r].
Qed.

Lemma map_fmt_to_f32_props : forall (F : ieee_binary_fmt) (xs : list (fmt_float F)),
  (fmt_prec F <= 24)%Z ->
  (fmt_emax F <= 128)%Z ->
  (-149 <= fmt_emin F)%Z ->
  Forall (fun x => fmt_is_finite F x = true) xs ->
  Forall (fun x => f32_is_finite x = true) (map (fmt_to_f32 F) xs) /\
  sum_R (map (fmt_to_f32 F) xs) = fmt_sum_R F xs /\
  sum_R_abs (map (fmt_to_f32 F) xs) = fmt_sum_R_abs F xs.
Proof.
  intros F xs Hprec Hemax Hemin Hfin.
  induction Hfin as [|x rest Hx Hrest [IHfin [IHsum IHabs]]]; cbn; [repeat split; auto|].
  destruct (fmt_to_f32_exact F x Hprec Hemax Hemin Hx) as [Hf32 Hr32].
  repeat split.
  - constructor; assumption.
  - rewrite Hr32, IHsum. reflexivity.
  - rewrite Hr32, IHabs. reflexivity.
Qed.

Lemma f32_to_fmt_correct : forall (F : ieee_binary_fmt) (x : f32),
  f32_is_finite x = true ->
  (1 + u_fmt F) * Rabs (f32_to_R x) + eta_fmt F <= fmax_fmt F ->
  fmt_is_finite F (f32_to_fmt F x) = true /\
  Rabs (fmt_to_R F (f32_to_fmt F x)) <= (1 + u_fmt F) * Rabs (f32_to_R x) + eta_fmt F /\
  Rabs (fmt_to_R F (f32_to_fmt F x) - f32_to_R x) <= u_fmt F * Rabs (f32_to_R x) + eta_fmt F.
Proof.
  intros F x Hfin Hnoov.
  destruct x as [s | s | s pl Hpl | s m e Hbounded]; try discriminate.
  - cbn [f32_to_fmt fmt_is_finite fmt_to_R f32_to_R Binary.B2R Binary.is_finite].
    pose proof (eta_fmt_pos F). rewrite Rabs_R0.
    replace (0 - 0) with 0 by ring. rewrite Rabs_R0.
    repeat split; lra.
  - cbn [f32_to_fmt].
    pose proof (Binary.binary_normalize_correct (fmt_prec F) (fmt_emax F)
                  (fmt_prec_gt_0 F) (fmt_prec_lt_emax F)
                  BinarySingleNaN.mode_NE (cond_Zopp s (Z.pos m)) e s) as Hbn.
    set (v := F2R (Float radix2 (cond_Zopp s (Z.pos m)) e)).
    change (f32_to_R (Binary.B754_finite 24 128 s m e Hbounded)) with v in *.
    set (r := round radix2 (SpecFloat.fexp (fmt_prec F) (fmt_emax F))
                (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) v).
    pose proof (fmt_round_error F v) as Herr. fold r in Herr.
    assert (Hr_abs : Rabs r <= (1 + u_fmt F) * Rabs v + eta_fmt F).
    { assert (Htri : Rabs r <= Rabs v + Rabs (r - v)).
      { replace r with (v + (r - v)) at 1 by ring. apply Rabs_triang. }
      lra. }
    assert (Hr_lt : Rabs r < bpow radix2 (fmt_emax F)).
    { pose proof (fmax_fmt_lt_bpow_emax F). lra. }
    fold v in Hbn. fold r in Hbn.
    rewrite Rlt_bool_true in Hbn by exact Hr_lt.
    destruct Hbn as [Hb2r [Hbfin _]].
    unfold fmt_is_finite, fmt_to_R. rewrite Hb2r.
    repeat split; assumption.
Qed.

(** *** Concrete Format Instantiations: BF16, FP16, FP32 *)

Definition bf16_fmt : ieee_binary_fmt.
Proof.
  refine {| fmt_prec := 8; fmt_emax := 128 |}; [lia | unfold BinarySingleNaN.Prec_lt_emax; lia].
Defined.

Definition f16_fmt : ieee_binary_fmt.
Proof.
  refine {| fmt_prec := 11; fmt_emax := 16 |}; [lia | unfold BinarySingleNaN.Prec_lt_emax; lia].
Defined.

Definition f32_fmt : ieee_binary_fmt.
Proof.
  refine {| fmt_prec := 24; fmt_emax := 128 |}; [lia | unfold BinarySingleNaN.Prec_lt_emax; lia].
Defined.

Definition bf16 : Type := fmt_float bf16_fmt.
Definition f16 : Type := fmt_float f16_fmt.

Definition u_bf16 : R := u_fmt bf16_fmt.
Definition eta_bf16 : R := eta_fmt bf16_fmt.
Definition ftz_bf16 : R := ftz_fmt bf16_fmt.
Definition fmax_bf16 : R := fmax_fmt bf16_fmt.
Definition gamma_bf16 (n : nat) : R := gamma_fmt bf16_fmt n.
Definition bf16_envelope (d m : nat) (S : R) : R := fmt_red_envelope bf16_fmt d m S.
Definition bf16_envelope_ftz (d m : nat) (S : R) : R := fmt_red_envelope_ftz bf16_fmt d m S.
Definition round_bf16 (x : f32) : bf16 := f32_to_fmt bf16_fmt x.
Definition bf16_to_f32 (x : bf16) : f32 := fmt_to_f32 bf16_fmt x.

Definition u_f16 : R := u_fmt f16_fmt.
Definition eta_f16 : R := eta_fmt f16_fmt.
Definition ftz_f16 : R := ftz_fmt f16_fmt.
Definition fmax_f16 : R := fmax_fmt f16_fmt.
Definition gamma_f16 (n : nat) : R := gamma_fmt f16_fmt n.
Definition f16_envelope (d m : nat) (S : R) : R := fmt_red_envelope f16_fmt d m S.
Definition f16_envelope_ftz (d m : nat) (S : R) : R := fmt_red_envelope_ftz f16_fmt d m S.
Definition round_f16 (x : f32) : f16 := f32_to_fmt f16_fmt x.
Definition f16_to_f32 (x : f16) : f32 := fmt_to_f32 f16_fmt x.

(** Concrete constant identities and inequalities. *)
Lemma u_bf16_eq : u_bf16 = bpow radix2 (-8).
Proof. reflexivity. Qed.

Lemma eta_bf16_eq : eta_bf16 = bpow radix2 (-134).
Proof. reflexivity. Qed.

Lemma ftz_bf16_eq : ftz_bf16 = bpow radix2 (-126).
Proof. reflexivity. Qed.

Lemma fmax_bf16_eq : fmax_bf16 = (2 - bpow radix2 (-7)) * bpow radix2 127.
Proof. reflexivity. Qed.

Lemma u_f16_eq : u_f16 = bpow radix2 (-11).
Proof. reflexivity. Qed.

Lemma eta_f16_eq : eta_f16 = bpow radix2 (-25).
Proof. reflexivity. Qed.

Lemma ftz_f16_eq : ftz_f16 = bpow radix2 (-14).
Proof. reflexivity. Qed.

Lemma fmax_f16_eq_65504 : fmax_f16 = 65504.
Proof.
  unfold fmax_f16. rewrite fmax_fmt_eq_sub.
  unfold f16_fmt. cbn. lra.
Qed.

Lemma u_bf16_pos : 0 < u_bf16.
Proof. apply u_fmt_pos. Qed.

Lemma u_f16_pos : 0 < u_f16.
Proof. apply u_fmt_pos. Qed.

Lemma eta_le_ftz_bf16 : eta_bf16 <= ftz_bf16.
Proof. apply eta_fmt_le_ftz_fmt. Qed.

Lemma eta_le_ftz_f16 : eta_f16 <= ftz_f16.
Proof. apply eta_fmt_le_ftz_fmt. Qed.

(** FP32 parametric instantiation matches [CollectiveFloatBounds] definitionally. *)
Lemma f32_fmt_matches_collective_bounds :
  u_fmt f32_fmt = u_f32 /\
  eta_fmt f32_fmt = eta_f32 /\
  ftz_fmt f32_fmt = ftz_f32 /\
  (forall n, gamma_fmt f32_fmt n = gamma_f32 n) /\
  (forall d m S, fmt_red_envelope f32_fmt d m S = tree_f32_envelope d m S).
Proof.
  repeat split; reflexivity.
Qed.

(** ** 2. BF16 Multi-GPU Collective Envelopes *)

(** Native BF16 collective reduction over [W] finite BF16 partials along ANY
    binary reduction tree of depth [<= d_cap] (including sequential/ring depth
    [W - 1] and balanced-tree depth [Nat.log2_up W]) under the explicit
    no-overflow guard [(1 + gamma_bf16 d_cap) * S + ... <= fmax_bf16]. *)
Theorem bf16_native_allreduce_envelope :
  forall (xs : list bf16) (t : fmt_red_tree bf16_fmt) (d_cap : nat),
    Permutation xs (ftree_leaves bf16_fmt t) ->
    Forall (fun x => fmt_is_finite bf16_fmt x = true) xs ->
    (ftree_depth bf16_fmt t <= d_cap)%nat ->
    let W := length xs in
    let S := fmt_sum_R_abs bf16_fmt xs in
    INR d_cap * u_bf16 < 1 ->
    (1 + gamma_bf16 d_cap) * S +
      (INR (W - 1)%nat / (1 - INR d_cap * u_bf16)) * eta_bf16 <= fmax_bf16 ->
    fmt_is_finite bf16_fmt (ftree_eval bf16_fmt t) = true /\
    Rabs (fmt_to_R bf16_fmt (ftree_eval bf16_fmt t)) <= fmax_bf16 /\
    Rabs (fmt_to_R bf16_fmt (ftree_eval bf16_fmt t) - fmt_sum_R bf16_fmt xs) <=
      bf16_envelope d_cap (W - 1)%nat S.
Proof.
  intros xs t d_cap Hperm Hfin Hdcap W S Hdu Hnoov.
  destruct (fmt_red_tree_depth_envelope bf16_fmt xs t d_cap Hperm Hfin Hdcap Hdu Hnoov)
    as [Hft [Habs Herr]].
  repeat split; [exact Hft | eapply Rle_trans; [exact Habs | exact Hnoov] | exact Herr].
Qed.

(** Native BF16 sequential/ring AllReduce specialization (depth [W - 1]). *)
Theorem bf16_native_sequential_allreduce_envelope :
  forall (xs ys : list bf16),
    let W := length xs in
    let S := fmt_sum_R_abs bf16_fmt xs in
    (1 <= W)%nat ->
    Permutation xs ys ->
    Forall (fun x => fmt_is_finite bf16_fmt x = true) xs ->
    INR (W - 1)%nat * u_bf16 < 1 ->
    (1 + gamma_bf16 (W - 1)%nat) * S +
      (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_bf16)) * eta_bf16 <= fmax_bf16 ->
    let t := build_seq_tree bf16_fmt ys in
    fmt_is_finite bf16_fmt (ftree_eval bf16_fmt t) = true /\
    Rabs (fmt_to_R bf16_fmt (ftree_eval bf16_fmt t)) <= fmax_bf16 /\
    Rabs (fmt_to_R bf16_fmt (ftree_eval bf16_fmt t) - fmt_sum_R bf16_fmt xs) <=
      bf16_envelope (W - 1)%nat (W - 1)%nat S.
Proof.
  intros xs ys W S HW Hperm Hfin Hwu Hnoov t.
  assert (Hlen_ys : (1 <= length ys)%nat).
  { rewrite <- (Permutation_length Hperm). exact HW. }
  destruct (build_seq_tree_spec bf16_fmt ys Hlen_ys) as [Hlvs Hdep].
  unfold t.
  apply bf16_native_allreduce_envelope with (d_cap := (W - 1)%nat);
    [rewrite Hlvs; exact Hperm
    |exact Hfin
    |rewrite Hdep; pose proof (Permutation_length Hperm); change (fmt_float bf16_fmt) with bf16 in *; unfold W; lia
    |exact Hwu
    |exact Hnoov].
Qed.

(** FP32-accumulated BF16 collective AllReduce: losslessly widens [W] finite
    BF16 partials to FP32, composes ANY finite FP32 collective accumulator
    satisfying error bound [eps_f32] (discharged by [CollectiveFloatBounds]),
    and narrows the final accumulator to BF16 via RNE [round_bf16]. *)
Theorem bf16_fp32_accum_allreduce_envelope :
  forall (xs : list bf16) (acc_f32 : f32) (eps_f32 : R),
    let exact := fmt_sum_R bf16_fmt xs in
    Forall (fun x => fmt_is_finite bf16_fmt x = true) xs ->
    0 <= eps_f32 ->
    f32_is_finite acc_f32 = true ->
    Rabs (f32_to_R acc_f32 - sum_R (map bf16_to_f32 xs)) <= eps_f32 ->
    (1 + u_bf16) * (Rabs exact + eps_f32) + eta_bf16 <= fmax_bf16 ->
    fmt_is_finite bf16_fmt (round_bf16 acc_f32) = true /\
    Rabs (fmt_to_R bf16_fmt (round_bf16 acc_f32)) <= fmax_bf16 /\
    Rabs (fmt_to_R bf16_fmt (round_bf16 acc_f32) - exact) <=
      u_bf16 * Rabs exact + (1 + u_bf16) * eps_f32 + eta_bf16.
Proof.
  intros xs acc_f32 eps_f32 exact Hfin Heps Hf32 Herr_f32 Hnoov.
  destruct (map_fmt_to_f32_props bf16_fmt xs ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Hfin)
    as [_ [Hsum_eq _]].
  change (map (fmt_to_f32 bf16_fmt) xs) with (map bf16_to_f32 xs) in Hsum_eq.
  rewrite Hsum_eq in Herr_f32. fold exact in Herr_f32.
  assert (Habs_acc : Rabs (f32_to_R acc_f32) <= Rabs exact + eps_f32).
  { replace (f32_to_R acc_f32) with (exact + (f32_to_R acc_f32 - exact)) at 1 by ring.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  pose proof u_bf16_pos as Hu.
  assert (Hnoov_acc : (1 + u_bf16) * Rabs (f32_to_R acc_f32) + eta_bf16 <= fmax_bf16) by nra.
  destruct (f32_to_fmt_correct bf16_fmt acc_f32 Hf32 Hnoov_acc) as [Hbfin [Habs_r Hrnd_err]].
  change (f32_to_fmt bf16_fmt acc_f32) with (round_bf16 acc_f32) in Hbfin, Habs_r, Hrnd_err.
  change (u_fmt bf16_fmt) with u_bf16 in Habs_r, Hrnd_err.
  change (eta_fmt bf16_fmt) with eta_bf16 in Habs_r, Hrnd_err.
  repeat split.
  - exact Hbfin.
  - lra.
  - replace (fmt_to_R bf16_fmt (round_bf16 acc_f32) - exact)
      with ((fmt_to_R bf16_fmt (round_bf16 acc_f32) - f32_to_R acc_f32) +
            (f32_to_R acc_f32 - exact)) by ring.
    eapply Rle_trans; [apply Rabs_triang | nra].
Qed.

(** Instantiated FP32-accumulated BF16 balanced-tree AllReduce composing
    [CollectiveFloatBounds.balanced_tree_f32_allreduce_envelope] + [round_bf16]. *)
Theorem bf16_fp32_tree_allreduce_envelope :
  forall (xs : list bf16),
    let W := length xs in
    let d := Nat.log2_up W in
    let S := fmt_sum_R_abs bf16_fmt xs in
    let exact := fmt_sum_R bf16_fmt xs in
    let eps_f32 := tree_f32_envelope d (W - 1)%nat S in
    let acc := tree_eval (build_balanced_tree (map bf16_to_f32 xs)) in
    (1 <= W)%nat ->
    Forall (fun x => fmt_is_finite bf16_fmt x = true) xs ->
    INR d * u_f32 < 1 ->
    (1 + u_f32) * (S + eps_f32) + eta_f32 < f32_max_R ->
    (1 + u_bf16) * (Rabs exact + eps_f32) + eta_bf16 <= fmax_bf16 ->
    fmt_is_finite bf16_fmt (round_bf16 acc) = true /\
    Rabs (fmt_to_R bf16_fmt (round_bf16 acc) - exact) <=
      u_bf16 * Rabs exact + (1 + u_bf16) * eps_f32 + eta_bf16.
Proof.
  intros xs W d S exact eps_f32 acc HW Hfin Hdu Hnoov32 Hnoov16.
  destruct (map_fmt_to_f32_props bf16_fmt xs ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Hfin)
    as [Hf32_all [_ Habs_eq]].
  change (map (fmt_to_f32 bf16_fmt) xs) with (map bf16_to_f32 xs) in Hf32_all, Habs_eq.
  pose proof (balanced_tree_f32_allreduce_envelope (map bf16_to_f32 xs)) as Hbal.
  rewrite length_map, Habs_eq in Hbal.
  fold W d S eps_f32 acc in Hbal.
  destruct (Hbal HW Hf32_all Hdu Hnoov32) as [Hacc_fin Hacc_err].
  assert (Heps_nonneg : 0 <= eps_f32).
  { unfold eps_f32, tree_f32_envelope.
    pose proof (gamma_f32_nonneg d Hdu).
    pose proof (fmt_sum_R_abs_nonneg bf16_fmt xs). fold S in H0.
    pose proof (pos_INR (W - 1)%nat). pose proof eta_f32_pos.
    assert (Hinv : 0 < / (1 - INR d * u_f32)) by (apply Rinv_0_lt_compat; lra).
    assert (Hmid : 0 <= INR (W - 1)%nat * / (1 - INR d * u_f32)) by nra.
    unfold Rdiv. nra. }
  destruct (bf16_fp32_accum_allreduce_envelope xs acc eps_f32 Hfin Heps_nonneg Hacc_fin Hacc_err Hnoov16)
    as [Hbfin [_ Herr]].
  split; assumption.
Qed.

(** ** 3. FP16 Multi-GPU Collective Envelopes with Explicit [65504] Overflow Guard *)

(** Native FP16 collective reduction over [W] finite FP16 partials along ANY
    binary reduction tree of depth [<= d_cap]. Under the explicit strict [65504]
    no-overflow guard, proves:
    - IEEE 754 binary16 finiteness,
    - strict magnitude safety [|result| < 65504],
    - Higham depth-[d_cap] gradual-underflow envelope ([f16_envelope], floor [eta_f16]),
    - and FTZ-relaxed envelope ([f16_envelope_ftz], floor [ftz_f16]). *)
Theorem fp16_native_allreduce_envelope :
  forall (xs : list f16) (t : fmt_red_tree f16_fmt) (d_cap : nat),
    Permutation xs (ftree_leaves f16_fmt t) ->
    Forall (fun x => fmt_is_finite f16_fmt x = true) xs ->
    (ftree_depth f16_fmt t <= d_cap)%nat ->
    let W := length xs in
    let S := fmt_sum_R_abs f16_fmt xs in
    INR d_cap * u_f16 < 1 ->
    (1 + gamma_f16 d_cap) * S +
      (INR (W - 1)%nat / (1 - INR d_cap * u_f16)) * eta_f16 < 65504 ->
    fmt_is_finite f16_fmt (ftree_eval f16_fmt t) = true /\
    Rabs (fmt_to_R f16_fmt (ftree_eval f16_fmt t)) < 65504 /\
    Rabs (fmt_to_R f16_fmt (ftree_eval f16_fmt t) - fmt_sum_R f16_fmt xs) <=
      f16_envelope d_cap (W - 1)%nat S /\
    Rabs (fmt_to_R f16_fmt (ftree_eval f16_fmt t) - fmt_sum_R f16_fmt xs) <=
      f16_envelope_ftz d_cap (W - 1)%nat S.
Proof.
  intros xs t d_cap Hperm Hfin Hdcap W S Hdu Hnoov.
  assert (Hnoov_le : (1 + gamma_f16 d_cap) * S +
                     (INR (W - 1)%nat / (1 - INR d_cap * u_f16)) * eta_f16 <= fmax_f16).
  { rewrite fmax_f16_eq_65504. lra. }
  destruct (fmt_red_tree_depth_envelope f16_fmt xs t d_cap Hperm Hfin Hdcap Hdu Hnoov_le)
    as [Hft [Habs Herr]].
  pose proof (fmt_red_envelope_le_ftz f16_fmt d_cap (W - 1)%nat S Hdu) as Hle_ftz.
  repeat split.
  - exact Hft.
  - eapply Rle_lt_trans; [exact Habs | exact Hnoov].
  - exact Herr.
  - eapply Rle_trans; [exact Herr | exact Hle_ftz].
Qed.

(** Non-strict [<= 65504] variant proving finiteness and [<= 65504] safety up to
    the exact maximum finite IEEE 754 binary16 representable value [65504]. *)
Theorem fp16_native_allreduce_envelope_le_65504 :
  forall (xs : list f16) (t : fmt_red_tree f16_fmt) (d_cap : nat),
    Permutation xs (ftree_leaves f16_fmt t) ->
    Forall (fun x => fmt_is_finite f16_fmt x = true) xs ->
    (ftree_depth f16_fmt t <= d_cap)%nat ->
    let W := length xs in
    let S := fmt_sum_R_abs f16_fmt xs in
    INR d_cap * u_f16 < 1 ->
    (1 + gamma_f16 d_cap) * S +
      (INR (W - 1)%nat / (1 - INR d_cap * u_f16)) * eta_f16 <= 65504 ->
    fmt_is_finite f16_fmt (ftree_eval f16_fmt t) = true /\
    Rabs (fmt_to_R f16_fmt (ftree_eval f16_fmt t)) <= 65504 /\
    Rabs (fmt_to_R f16_fmt (ftree_eval f16_fmt t) - fmt_sum_R f16_fmt xs) <=
      f16_envelope d_cap (W - 1)%nat S.
Proof.
  intros xs t d_cap Hperm Hfin Hdcap W S Hdu Hnoov.
  rewrite <- fmax_f16_eq_65504 in Hnoov |- *.
  destruct (fmt_red_tree_depth_envelope f16_fmt xs t d_cap Hperm Hfin Hdcap Hdu Hnoov)
    as [Hft [Habs Herr]].
  repeat split; [exact Hft | eapply Rle_trans; [exact Habs | exact Hnoov] | exact Herr].
Qed.

(** Hardware FTZ-mode FP16 reduction tree envelope ([add.rn.ftz.f16]): for any
    FTZ addition step with flush floor [ftz_f16 = 2^-14] and explicit [< 65504]
    no-overflow guard, proves strict [< 65504] magnitude safety and
    [f16_envelope_ftz d_cap (W - 1) S]. *)
Theorem fp16_native_ftz_allreduce_envelope :
  forall (add_ftz : R -> R -> R) (xs : list R) (t : real_red_tree) (d_cap : nat),
    (forall a b, Rabs (add_ftz a b - (a + b)) <= u_f16 * Rabs (a + b) + ftz_f16) ->
    Permutation xs (rtree_leaves t) ->
    (rtree_depth t <= d_cap)%nat ->
    let W := length xs in
    let S := sum_list_R_abs xs in
    INR d_cap * u_f16 < 1 ->
    (1 + gamma_f16 d_cap) * S +
      (INR (W - 1)%nat / (1 - INR d_cap * u_f16)) * ftz_f16 < 65504 ->
    Rabs (rtree_eval add_ftz t) < 65504 /\
    Rabs (rtree_eval add_ftz t - sum_list_R xs) <=
      f16_envelope_ftz d_cap (W - 1)%nat S.
Proof.
  intros add_ftz xs t d_cap Hadd Hperm Hdcap W S Hdu Hnoov.
  destruct (fmt_red_tree_ftz_envelope f16_fmt add_ftz xs t d_cap Hadd Hperm Hdcap Hdu)
    as [Habs Herr].
  split; [eapply Rle_lt_trans; [exact Habs | exact Hnoov] | exact Herr].
Qed.

(** FP32-accumulated FP16 collective AllReduce with explicit [65504]
    final-narrowing overflow guard. *)
Theorem fp16_fp32_accum_allreduce_envelope :
  forall (xs : list f16) (acc_f32 : f32) (eps_f32 : R),
    let exact := fmt_sum_R f16_fmt xs in
    Forall (fun x => fmt_is_finite f16_fmt x = true) xs ->
    0 <= eps_f32 ->
    f32_is_finite acc_f32 = true ->
    Rabs (f32_to_R acc_f32 - sum_R (map f16_to_f32 xs)) <= eps_f32 ->
    (1 + u_f16) * (Rabs exact + eps_f32) + eta_f16 < 65504 ->
    fmt_is_finite f16_fmt (round_f16 acc_f32) = true /\
    Rabs (fmt_to_R f16_fmt (round_f16 acc_f32)) < 65504 /\
    Rabs (fmt_to_R f16_fmt (round_f16 acc_f32) - exact) <=
      u_f16 * Rabs exact + (1 + u_f16) * eps_f32 + eta_f16.
Proof.
  intros xs acc_f32 eps_f32 exact Hfin Heps Hf32 Herr_f32 Hnoov.
  destruct (map_fmt_to_f32_props f16_fmt xs ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Hfin)
    as [_ [Hsum_eq _]].
  change (map (fmt_to_f32 f16_fmt) xs) with (map f16_to_f32 xs) in Hsum_eq.
  rewrite Hsum_eq in Herr_f32. fold exact in Herr_f32.
  assert (Habs_acc : Rabs (f32_to_R acc_f32) <= Rabs exact + eps_f32).
  { replace (f32_to_R acc_f32) with (exact + (f32_to_R acc_f32 - exact)) at 1 by ring.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  pose proof u_f16_pos as Hu.
  assert (Hnoov_acc_lt : (1 + u_f16) * Rabs (f32_to_R acc_f32) + eta_f16 < 65504) by nra.
  assert (Hnoov_acc : (1 + u_f16) * Rabs (f32_to_R acc_f32) + eta_f16 <= fmax_f16).
  { rewrite fmax_f16_eq_65504. lra. }
  destruct (f32_to_fmt_correct f16_fmt acc_f32 Hf32 Hnoov_acc) as [Hbfin [Habs_r Hrnd_err]].
  change (f32_to_fmt f16_fmt acc_f32) with (round_f16 acc_f32) in Hbfin, Habs_r, Hrnd_err.
  change (u_fmt f16_fmt) with u_f16 in Habs_r, Hrnd_err.
  change (eta_fmt f16_fmt) with eta_f16 in Habs_r, Hrnd_err.
  repeat split.
  - exact Hbfin.
  - lra.
  - replace (fmt_to_R f16_fmt (round_f16 acc_f32) - exact)
      with ((fmt_to_R f16_fmt (round_f16 acc_f32) - f32_to_R acc_f32) +
            (f32_to_R acc_f32 - exact)) by ring.
    eapply Rle_trans; [apply Rabs_triang | nra].
Qed.

(** Instantiated FP32-accumulated FP16 balanced-tree AllReduce with explicit
    [65504] final-narrowing guard. *)
Theorem fp16_fp32_tree_allreduce_envelope :
  forall (xs : list f16),
    let W := length xs in
    let d := Nat.log2_up W in
    let S := fmt_sum_R_abs f16_fmt xs in
    let exact := fmt_sum_R f16_fmt xs in
    let eps_f32 := tree_f32_envelope d (W - 1)%nat S in
    let acc := tree_eval (build_balanced_tree (map f16_to_f32 xs)) in
    (1 <= W)%nat ->
    Forall (fun x => fmt_is_finite f16_fmt x = true) xs ->
    INR d * u_f32 < 1 ->
    (1 + u_f32) * (S + eps_f32) + eta_f32 < f32_max_R ->
    (1 + u_f16) * (Rabs exact + eps_f32) + eta_f16 < 65504 ->
    fmt_is_finite f16_fmt (round_f16 acc) = true /\
    Rabs (fmt_to_R f16_fmt (round_f16 acc)) < 65504 /\
    Rabs (fmt_to_R f16_fmt (round_f16 acc) - exact) <=
      u_f16 * Rabs exact + (1 + u_f16) * eps_f32 + eta_f16.
Proof.
  intros xs W d S exact eps_f32 acc HW Hfin Hdu Hnoov32 Hnoov16.
  destruct (map_fmt_to_f32_props f16_fmt xs ltac:(cbn; lia) ltac:(cbn; lia) ltac:(cbn; lia) Hfin)
    as [Hf32_all [_ Habs_eq]].
  change (map (fmt_to_f32 f16_fmt) xs) with (map f16_to_f32 xs) in Hf32_all, Habs_eq.
  pose proof (balanced_tree_f32_allreduce_envelope (map f16_to_f32 xs)) as Hbal.
  rewrite length_map, Habs_eq in Hbal.
  fold W d S eps_f32 acc in Hbal.
  destruct (Hbal HW Hf32_all Hdu Hnoov32) as [Hacc_fin Hacc_err].
  assert (Heps_nonneg : 0 <= eps_f32).
  { unfold eps_f32, tree_f32_envelope.
    pose proof (gamma_f32_nonneg d Hdu).
    pose proof (fmt_sum_R_abs_nonneg f16_fmt xs). fold S in H0.
    pose proof (pos_INR (W - 1)%nat). pose proof eta_f32_pos.
    assert (Hinv : 0 < / (1 - INR d * u_f32)) by (apply Rinv_0_lt_compat; lra).
    assert (Hmid : 0 <= INR (W - 1)%nat * / (1 - INR d * u_f32)) by nra.
    unfold Rdiv. nra. }
  exact (fp16_fp32_accum_allreduce_envelope xs acc eps_f32 Hfin Heps_nonneg Hacc_fin Hacc_err Hnoov16).
Qed.

(** ** 4. FP8 ([E4M3] / [E5M2]) WGMMA + Tier-3 FP32 Collective Pipeline Composition *)

Inductive fp8_wgmma_mode : Type :=
| FP8_E4M3
| FP8_E5M2.

(** Per-dot relative norm budgets matching KCert's [e4m3_mma_cap_parameters]
    ([34 * 2^-10]) and [e5m2_mma_cap_parameters] ([34 * 2^-11]) in
    [Kcert.Spec.target.MmaFp8Numerics] / [h100_wgmma_e4m3_numerical_conformance] /
    [h100_wgmma_e5m2_numerical_conformance]. *)
Definition fp8_e4m3_wgmma_rel : R := 34 * bpow radix2 (-10).
Definition fp8_e5m2_wgmma_rel : R := 34 * bpow radix2 (-11).
Definition fp8_wgmma_flush_unit : R := 34 * ftz_f32.

Definition fp8_wgmma_rel_budget (mode : fp8_wgmma_mode) : R :=
  match mode with
  | FP8_E4M3 => fp8_e4m3_wgmma_rel
  | FP8_E5M2 => fp8_e5m2_wgmma_rel
  end.

Lemma fp8_wgmma_rel_budget_pos : forall mode, 0 < fp8_wgmma_rel_budget mode.
Proof.
  intros []; unfold fp8_wgmma_rel_budget, fp8_e4m3_wgmma_rel, fp8_e5m2_wgmma_rel;
    [pose proof (bpow_gt_0 radix2 (-10)) | pose proof (bpow_gt_0 radix2 (-11))]; lra.
Qed.

Lemma fp8_wgmma_flush_unit_pos : 0 < fp8_wgmma_flush_unit.
Proof.
  unfold fp8_wgmma_flush_unit. pose proof ftz_f32_pos. lra.
Qed.

(** Composes per-rank FP8 ([E4M3] or [E5M2]) WGMMA GEMM error
    [fp8_wgmma_rel_budget mode * norm_cap + delta_wgmma] across [W] ranks with
    any Tier-3 FP32 AllReduce / ReduceScatter having relative factor [eps_coll]
    and additive underflow/FTZ allowance [delta_coll] via
    [CollectiveFloatBounds.gemm_collective_error_compose]. *)
Theorem fp8_gemm_collective_error_compose :
  forall (mode : fp8_wgmma_mode) (exact computed : list R)
         (reduced norm_cap delta_wgmma eps_coll delta_coll : R),
    0 <= norm_cap ->
    0 <= delta_wgmma ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    let eps_fp8 := fp8_wgmma_rel_budget mode * norm_cap + delta_wgmma in
    Forall2 (fun c e => Rabs (c - e) <= eps_fp8) computed exact ->
    Rabs (reduced - sum_list_R computed) <= eps_coll * sum_list_R_abs computed + delta_coll ->
    let W := length exact in
    Rabs (reduced - sum_list_R exact) <=
      (1 + eps_coll) * (INR W * eps_fp8) + eps_coll * sum_list_R_abs exact + delta_coll.
Proof.
  intros mode exact computed reduced norm_cap delta_wgmma eps_coll delta_coll
         Hnorm Hdw Hec Hdc eps_fp8 Hloc Hcoll W.
  assert (Heps_nonneg : 0 <= eps_fp8).
  { unfold eps_fp8. pose proof (fp8_wgmma_rel_budget_pos mode). nra. }
  exact (gemm_collective_error_compose exact computed reduced eps_fp8 eps_coll delta_coll
           Heps_nonneg Hec Hdc Hloc Hcoll).
Qed.

(** Instantiated FP8 WGMMA + Tier-3 linear ring FP32 AllReduce / ReduceScatter
    end-to-end bound discharging [(eps_coll, delta_coll)] via
    [CollectiveFloatBounds.linear_ring_f32_allreduce_envelope]. *)
Theorem fp8_wgmma_ring_f32_allreduce_end_to_end :
  forall (mode : fp8_wgmma_mode) (r : nat) (exact : list R) (partials : list f32)
         (norm_cap delta_wgmma : R),
    let W := length exact in
    let S_comp := sum_R_abs partials in
    let eps_fp8 := fp8_wgmma_rel_budget mode * norm_cap + delta_wgmma in
    (1 <= W)%nat ->
    0 <= norm_cap ->
    0 <= delta_wgmma ->
    Forall (fun x => f32_is_finite x = true) partials ->
    Forall2 (fun c e => Rabs (f32_to_R c - e) <= eps_fp8) partials exact ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (S_comp + atomic_f32_envelope (W - 1)%nat S_comp) + eta_f32 < f32_max_R ->
    f32_is_finite (linear_f32_reduce (ring_rotate r partials)) = true /\
    Rabs (f32_to_R (linear_f32_reduce (ring_rotate r partials)) - sum_list_R exact) <=
      (1 + gamma_f32 (W - 1)%nat) * (INR W * eps_fp8) +
      gamma_f32 (W - 1)%nat * sum_list_R_abs exact +
      (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32.
Proof.
  intros mode r exact partials norm_cap delta_wgmma W S_comp eps_fp8
         HW Hnorm Hdw Hfin Hloc Hwu Hnoov.
  assert (Hlen : length partials = W) by (unfold W; eapply Forall2_length; exact Hloc).
  pose proof (linear_ring_f32_allreduce_envelope r partials) as Hring.
  rewrite Hlen in Hring.
  destruct (Hring HW Hfin Hwu Hnoov) as [Hf_end Herr_end].
  split; [exact Hf_end|].
  apply fp8_gemm_collective_error_compose
    with (mode := mode) (computed := map f32_to_R partials)
         (norm_cap := norm_cap) (delta_wgmma := delta_wgmma);
    [exact Hnorm
    |exact Hdw
    |apply gamma_f32_nonneg; exact Hwu
    |unfold Rdiv; apply Rmult_le_pos;
       [apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]
       |apply Rlt_le, eta_f32_pos]
    |clear - Hloc; induction Hloc; constructor; [assumption | exact IHHloc]
    |rewrite sum_list_R_map_f32, sum_list_R_abs_map_f32; exact Herr_end].
Qed.

(** Instantiated FP8 WGMMA + Tier-3 balanced-tree FP32 AllReduce end-to-end bound. *)
Theorem fp8_wgmma_tree_f32_allreduce_end_to_end :
  forall (mode : fp8_wgmma_mode) (exact : list R) (partials : list f32)
         (norm_cap delta_wgmma : R),
    let W := length exact in
    let d := Nat.log2_up W in
    let S_comp := sum_R_abs partials in
    let eps_fp8 := fp8_wgmma_rel_budget mode * norm_cap + delta_wgmma in
    (1 <= W)%nat ->
    0 <= norm_cap ->
    0 <= delta_wgmma ->
    Forall (fun x => f32_is_finite x = true) partials ->
    Forall2 (fun c e => Rabs (f32_to_R c - e) <= eps_fp8) partials exact ->
    INR d * u_f32 < 1 ->
    (1 + u_f32) * (S_comp + tree_f32_envelope d (W - 1)%nat S_comp) + eta_f32 < f32_max_R ->
    f32_is_finite (tree_eval (build_balanced_tree partials)) = true /\
    Rabs (f32_to_R (tree_eval (build_balanced_tree partials)) - sum_list_R exact) <=
      (1 + gamma_f32 d) * (INR W * eps_fp8) +
      gamma_f32 d * sum_list_R_abs exact +
      (INR (W - 1)%nat / (1 - INR d * u_f32)) * eta_f32.
Proof.
  intros mode exact partials norm_cap delta_wgmma W d S_comp eps_fp8
         HW Hnorm Hdw Hfin Hloc Hdu Hnoov.
  assert (Heps_nonneg : 0 <= eps_fp8).
  { unfold eps_fp8. pose proof (fp8_wgmma_rel_budget_pos mode). nra. }
  exact (gemm_tree_f32_allreduce_end_to_end exact partials eps_fp8
           HW Heps_nonneg Hfin Hloc Hdu Hnoov).
Qed.

(** ** 5. Ring Attention Online-Softmax Cross-Rank Error Composition *)

(** Exact global maximum over a list of rank-local maxima, invariant under ANY
    ring/tree arrival permutation by [Rmax] associativity and commutativity. *)
Definition list_Rmax (init : R) (xs : list R) : R :=
  fold_left Rmax xs init.

Lemma list_Rmax_step_comm : forall xs a b,
  list_Rmax (Rmax a b) xs = Rmax a (list_Rmax b xs).
Proof.
  induction xs as [|x rest IH]; intros a b; cbn [list_Rmax fold_left]; [reflexivity|].
  rewrite <- Rmax_assoc. exact (IH a (Rmax b x)).
Qed.

Lemma list_Rmax_perm : forall init xs ys,
  Permutation xs ys -> list_Rmax init xs = list_Rmax init ys.
Proof.
  intros init xs ys Hperm. revert init.
  induction Hperm as [|x l l' Hperm IH | x y l | l l' l'' H1 IH1 H2 IH2]; intros init; cbn.
  - reflexivity.
  - apply IH.
  - unfold list_Rmax. cbn [fold_left].
    replace (Rmax (Rmax init y) x) with (Rmax (Rmax init x) y)
      by (rewrite <- 2!Rmax_assoc, (Rmax_comm y x); reflexivity).
    reflexivity.
  - rewrite IH1, IH2. reflexivity.
Qed.

Lemma list_Rmax_ge_init : forall xs init, init <= list_Rmax init xs.
Proof.
  induction xs as [|x rest IH]; intros init; cbn [list_Rmax fold_left]; [lra|].
  eapply Rle_trans; [apply Rmax_l | apply IH].
Qed.

Lemma list_Rmax_ge_in : forall xs init x, In x xs -> x <= list_Rmax init xs.
Proof.
  induction xs as [|y rest IH]; intros init x Hin; [contradiction|].
  cbn [list_Rmax fold_left]. destruct Hin as [-> | Hin].
  - eapply Rle_trans; [apply Rmax_r | apply list_Rmax_ge_init].
  - apply IH. exact Hin.
Qed.

(** Exact global maximum of a nonempty list of rank maxima. *)
Definition ring_global_max (ms : list R) : R :=
  match ms with
  | [] => 0
  | m0 :: rest => list_Rmax m0 rest
  end.

Lemma ring_global_max_ge : forall ms m, In m ms -> m <= ring_global_max ms.
Proof.
  intros [|m0 rest] m Hin; [contradiction|].
  cbn [ring_global_max]. destruct Hin as [-> | Hin].
  - apply list_Rmax_ge_init.
  - apply list_Rmax_ge_in. exact Hin.
Qed.

(** Clean helper: [fold_left Rmax xs init <= U] whenever [init <= U] and all elements [<= U]. *)
Lemma list_Rmax_le : forall xs init U,
  init <= U ->
  (forall x, In x xs -> x <= U) ->
  list_Rmax init xs <= U.
Proof.
  induction xs as [|y rest IH]; intros init U Hinit Hall; cbn [list_Rmax fold_left]; [exact Hinit|].
  apply IH.
  - apply Rmax_lub; [exact Hinit | apply Hall; left; reflexivity].
  - intros x Hx. apply Hall. right. exact Hx.
Qed.

Lemma ring_global_max_perm : forall ms1 ms2,
  Permutation ms1 ms2 -> ring_global_max ms1 = ring_global_max ms2.
Proof.
  intros ms1 ms2 Hperm.
  destruct ms1 as [|a r1].
  - apply Permutation_nil in Hperm. subst. reflexivity.
  - destruct ms2 as [|b r2].
    + symmetry in Hperm. apply Permutation_nil in Hperm. discriminate.
    + apply Rle_antisym.
      * change (ring_global_max (a :: r1)) with (list_Rmax a r1). apply list_Rmax_le.
        -- apply ring_global_max_ge. eapply Permutation_in; [exact Hperm | left; reflexivity].
        -- intros x Hx. apply ring_global_max_ge.
           eapply Permutation_in; [exact Hperm | right; exact Hx].
      * change (ring_global_max (b :: r2)) with (list_Rmax b r2). apply list_Rmax_le.
        -- apply ring_global_max_ge. symmetry in Hperm.
           eapply Permutation_in; [exact Hperm | left; reflexivity].
        -- intros x Hx. apply ring_global_max_ge. symmetry in Hperm.
           eapply Permutation_in; [exact Hperm | right; exact Hx].
Qed.

Lemma exp_shift_bounds : forall m M,
  m <= M -> 0 < exp (m - M) /\ exp (m - M) <= 1.
Proof.
  intros m M Hle. split; [apply exp_pos|].
  rewrite <- exp_0.
  destruct (Rle_lt_or_eq_dec (m - M) 0 ltac:(lra)) as [Hlt | Heq].
  - left. apply exp_increasing. exact Hlt.
  - rewrite Heq. lra.
Qed.

(** Per-rank Ring Attention online-softmax statistics record:
    [(rank_m, rank_l, rank_o)] holding local max, local softmax denominator,
    and local unnormalized weighted value sum. *)
Record rank_attn_stats := {
  rank_m : R;
  rank_l : R;
  rank_o : R
}.

(** Exact per-rank rescaling weight [w_r = exp(m_r - M)]. *)
Definition exact_rank_weight (M : R) (st : rank_attn_stats) : R :=
  exp (rank_m st - M).

(** Weighted sum mismatch bound across [W] ranks when weights [w_r_hat] have
    error [<= eps_w] around [w_r in (0, 1]] and payloads [v_r_hat] have error
    [<= eps_v] around [v_r]. *)
Lemma weighted_sum_error_bound :
  forall (ws_exact ws_hat vs_exact vs_hat : list R) (eps_w eps_v : R),
    0 <= eps_w ->
    0 <= eps_v ->
    Forall (fun w => 0 < w /\ w <= 1) ws_exact ->
    Forall2 (fun wh w => Rabs (wh - w) <= eps_w) ws_hat ws_exact ->
    Forall2 (fun vh v => Rabs (vh - v) <= eps_v) vs_hat vs_exact ->
    Rabs (sum_list_R (map (fun '(wh, vh) => wh * vh) (combine ws_hat vs_hat)) -
          sum_list_R (map (fun '(w, v) => w * v) (combine ws_exact vs_exact)))
    <= eps_w * sum_list_R_abs vs_exact + INR (length vs_exact) * (1 + eps_w) * eps_v.
Proof.
  induction ws_exact as [|w ws IH];
    intros ws_hat vs_exact vs_hat eps_w eps_v Hew Hev Hw_b Hw_err Hv_err.
  - inversion Hw_err; subst.
    destruct vs_exact as [|v vs]; inversion Hv_err; subst.
    + cbn. replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
    + cbn [combine map sum_list_R sum_list_R_abs].
      replace (0 - 0) with 0 by ring. rewrite Rabs_R0.
      pose proof (Rabs_pos v). pose proof (sum_list_R_abs_nonneg_local vs).
      pose proof (pos_INR (length (v :: vs))).
      assert (Hprod : 0 <= (1 + eps_w) * eps_v) by nra. nra.
  - inversion Hw_b as [|? ? [Hw_pos Hw_le1] Hws_b]; subst.
    inversion Hw_err as [|wh ? whs ? Hwh Hws_err]; subst.
    destruct vs_exact as [|v vs]; inversion Hv_err as [|vh ? vhs ? Hvh Hvs_err]; subst.
    + cbn. replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
    + cbn [combine map sum_list_R sum_list_R_abs length].
      rewrite S_INR.
      specialize (IH whs vs vhs eps_w eps_v Hew Hev Hws_b Hws_err Hvs_err).
      assert (Hterm : Rabs (wh * vh - w * v) <= eps_w * Rabs v + (1 + eps_w) * eps_v).
      { replace (wh * vh - w * v)
          with ((wh - w) * v + w * (vh - v) + (wh - w) * (vh - v)) by ring.
        eapply Rle_trans; [apply Rabs_triang|].
        eapply Rle_trans; [apply Rplus_le_compat_r; apply Rabs_triang|].
        rewrite 3!Rabs_mult.
        rewrite (Rabs_right w) by lra.
        pose proof (Rabs_pos v). pose proof (Rabs_pos (wh - w)). pose proof (Rabs_pos (vh - v)).
        assert (Ht1 : Rabs (wh - w) * Rabs v <= eps_w * Rabs v) by nra.
        assert (Ht2 : w * Rabs (vh - v) <= 1 * eps_v) by nra.
        assert (Ht3 : Rabs (wh - w) * Rabs (vh - v) <= eps_w * eps_v) by nra.
        lra. }
      replace ((wh * vh + sum_list_R (map (fun '(wh0, vh0) => wh0 * vh0) (combine whs vhs))) -
               (w * v + sum_list_R (map (fun '(w0, v0) => w0 * v0) (combine ws vs))))
        with ((wh * vh - w * v) +
              (sum_list_R (map (fun '(wh0, vh0) => wh0 * vh0) (combine whs vhs)) -
               sum_list_R (map (fun '(w0, v0) => w0 * v0) (combine ws vs)))) by ring.
      eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

(** Core quotient perturbation lemma: for [L > 0], [|L_hat - L| <= err_L],
    [|O_hat - O| <= err_O], and positivity guard [L - err_L > 0], with exact
    [Y = O / L], proves [L_hat >= L - err_L > 0] and
    [|Y_hat - Y| <= (err_O + |Y| * err_L) / (L - err_L) + eps_div]. *)
Lemma softmax_quotient_error_bound :
  forall (O L O_hat L_hat Y_hat err_O err_L eps_div : R),
    0 < L ->
    0 <= err_O ->
    0 <= err_L ->
    0 <= eps_div ->
    0 < L - err_L ->
    Rabs (L_hat - L) <= err_L ->
    Rabs (O_hat - O) <= err_O ->
    Rabs (Y_hat - O_hat / L_hat) <= eps_div ->
    let Y := O / L in
    0 < L_hat /\
    L - err_L <= L_hat /\
    Rabs (Y_hat - Y) <= (err_O + Rabs Y * err_L) / (L - err_L) + eps_div.
Proof.
  intros O L O_hat L_hat Y_hat err_O err_L eps_div
         HL HerrO HerrL Hdiv Hguard HL_err HO_err HY_div Y.
  assert (HL_hat_ge : L - err_L <= L_hat).
  { apply Rabs_le_inv in HL_err. lra. }
  assert (HL_hat_pos : 0 < L_hat) by lra.
  repeat split; [exact HL_hat_pos | exact HL_hat_ge|].
  assert (HO_eq : O = Y * L).
  { unfold Y, Rdiv. rewrite Rmult_assoc, Rinv_l by lra. ring. }
  assert (Hq_ident : O_hat / L_hat - Y = ((O_hat - O) + Y * (L - L_hat)) / L_hat).
  { rewrite HO_eq. field. lra. }
  assert (Hq_err : Rabs (O_hat / L_hat - Y) <= (err_O + Rabs Y * err_L) / (L - err_L)).
  { rewrite Hq_ident.
    unfold Rdiv. rewrite Rabs_mult.
    rewrite Rabs_inv.
    rewrite (Rabs_right L_hat) by lra.
    assert (Hnum : Rabs ((O_hat - O) + Y * (L - L_hat)) <= err_O + Rabs Y * err_L).
    { eapply Rle_trans; [apply Rabs_triang|].
      rewrite Rabs_mult.
      replace (L - L_hat) with (- (L_hat - L)) by ring.
      rewrite Rabs_Ropp.
      pose proof (Rabs_pos Y). nra. }
    assert (Hinv_le : / L_hat <= / (L - err_L)).
    { apply Rinv_le_contravar; assumption. }
    assert (Hnum_nonneg : 0 <= err_O + Rabs Y * err_L).
    { pose proof (Rabs_pos Y). nra. }
    assert (Hinv_pos : 0 < / L_hat) by (apply Rinv_0_lt_compat; exact HL_hat_pos).
    eapply Rle_trans; [apply Rmult_le_compat_r; [left; exact Hinv_pos | exact Hnum]|].
    apply Rmult_le_compat_l; [exact Hnum_nonneg | exact Hinv_le]. }
  replace (Y_hat - Y) with ((Y_hat - O_hat / L_hat) + (O_hat / L_hat - Y)) by ring.
  eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

(** Ring Attention Online-Softmax Cross-Rank Error Composition:
    Given [W] sequence-parallel ranks with exact statistics [(m_r, l_r, o_r)],
    exact global maximum [M = ring_global_max (map rank_m exact_stats)],
    approximate local statistics [(m_r_hat, l_r_hat, o_r_hat)] with [m_r_hat = m_r],
    per-rank rescaling weight approximations [w_r_hat] ([|w_r_hat - exp(m_r - M)| <= eps_w]),
    collective summation errors [eps_L], [eps_O] (discharged by
    [CollectiveFloatBounds.linear_ring_f32_allreduce_envelope]), and final
    division rounding error [eps_div], proves denominator positivity
    [L_hat >= L - err_L > 0] and explicit upper bound on [|Y_hat - Y|]. *)
Theorem ring_attention_online_softmax_compose :
  forall (exact_stats hat_stats : list rank_attn_stats) (w_hats : list R)
         (L_hat O_hat Y_hat eps_w eps_l eps_o eps_L eps_O eps_div : R),
    let W := length exact_stats in
    let M := ring_global_max (map rank_m exact_stats) in
    let ws := map (exact_rank_weight M) exact_stats in
    let ls := map rank_l exact_stats in
    let os := map rank_o exact_stats in
    let ls_hat := map rank_l hat_stats in
    let os_hat := map rank_o hat_stats in
    let L := sum_list_R (map (fun '(w, l) => w * l) (combine ws ls)) in
    let O := sum_list_R (map (fun '(w, o) => w * o) (combine ws os)) in
    let Y := O / L in
    let err_L := eps_w * sum_list_R_abs ls + INR W * (1 + eps_w) * eps_l + eps_L in
    let err_O := eps_w * sum_list_R_abs os + INR W * (1 + eps_w) * eps_o + eps_O in
    0 <= eps_w ->
    0 <= eps_l ->
    0 <= eps_o ->
    0 <= eps_L ->
    0 <= eps_O ->
    0 <= eps_div ->
    0 < L ->
    0 < L - err_L ->
    Forall2 (fun sh se =>
      rank_m sh = rank_m se /\
      Rabs (rank_l sh - rank_l se) <= eps_l /\
      Rabs (rank_o sh - rank_o se) <= eps_o) hat_stats exact_stats ->
    Forall2 (fun wh w => Rabs (wh - w) <= eps_w) w_hats ws ->
    Rabs (L_hat - sum_list_R (map (fun '(wh, lh) => wh * lh) (combine w_hats ls_hat))) <= eps_L ->
    Rabs (O_hat - sum_list_R (map (fun '(wh, oh) => wh * oh) (combine w_hats os_hat))) <= eps_O ->
    Rabs (Y_hat - O_hat / L_hat) <= eps_div ->
    0 < L_hat /\
    L - err_L <= L_hat /\
    Rabs (Y_hat - Y) <= (err_O + Rabs Y * err_L) / (L - err_L) + eps_div.
Proof.
  intros exact_stats hat_stats w_hats L_hat O_hat Y_hat
         eps_w eps_l eps_o eps_L eps_O eps_div
         W M ws ls os ls_hat os_hat L O Y err_L err_O
         Hew Hel Heo HeL HeO Hdiv HL Hguard Hstats Hw HL_coll HO_coll HY_div.
  assert (Hw_bounds : Forall (fun w => 0 < w /\ w <= 1) ws).
  { unfold ws. rewrite Forall_map. apply Forall_forall.
    intros st Hst. unfold exact_rank_weight.
    apply exp_shift_bounds.
    unfold M. apply ring_global_max_ge.
    apply in_map. exact Hst. }
  assert (Hl_err : Forall2 (fun lh l => Rabs (lh - l) <= eps_l) ls_hat ls).
  { unfold ls_hat, ls. clear - Hstats.
    induction Hstats as [|sh se shs ses [_ [Hl _]] _ IH]; constructor; assumption. }
  assert (Ho_err : Forall2 (fun oh o => Rabs (oh - o) <= eps_o) os_hat os).
  { unfold os_hat, os. clear - Hstats.
    induction Hstats as [|sh se shs ses [_ [_ Ho]] _ IH]; constructor; assumption. }
  pose proof (weighted_sum_error_bound ws w_hats ls ls_hat eps_w eps_l
                Hew Hel Hw_bounds Hw Hl_err) as HsumL.
  pose proof (weighted_sum_error_bound ws w_hats os os_hat eps_w eps_o
                Hew Heo Hw_bounds Hw Ho_err) as HsumO.
  fold L in HsumL. fold O in HsumO.
  assert (Hlen_ls : length ls = W) by (unfold ls, W; apply length_map).
  assert (Hlen_os : length os = W) by (unfold os, W; apply length_map).
  rewrite Hlen_ls in HsumL. rewrite Hlen_os in HsumO.
  assert (HL_tot : Rabs (L_hat - L) <= err_L).
  { unfold err_L.
    replace (L_hat - L)
      with ((L_hat - sum_list_R (map (fun '(wh, lh) => wh * lh) (combine w_hats ls_hat))) +
            (sum_list_R (map (fun '(wh, lh) => wh * lh) (combine w_hats ls_hat)) - L)) by ring.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  assert (HO_tot : Rabs (O_hat - O) <= err_O).
  { unfold err_O.
    replace (O_hat - O)
      with ((O_hat - sum_list_R (map (fun '(wh, oh) => wh * oh) (combine w_hats os_hat))) +
            (sum_list_R (map (fun '(wh, oh) => wh * oh) (combine w_hats os_hat)) - O)) by ring.
    eapply Rle_trans; [apply Rabs_triang | lra]. }
  assert (HerrL_nonneg : 0 <= err_L).
  { unfold err_L.
    pose proof (sum_list_R_abs_nonneg_local ls).
    pose proof (pos_INR W).
    assert (0 <= INR W * (1 + eps_w)) by nra. nra. }
  assert (HerrO_nonneg : 0 <= err_O).
  { unfold err_O.
    pose proof (sum_list_R_abs_nonneg_local os).
    pose proof (pos_INR W).
    assert (0 <= INR W * (1 + eps_w)) by nra. nra. }
  exact (softmax_quotient_error_bound O L O_hat L_hat Y_hat err_O err_L eps_div
           HL HerrO_nonneg HerrL_nonneg Hdiv Hguard HL_tot HO_tot HY_div).
Qed.

(** Instantiated Ring Attention online-softmax theorem where both the
    rescaled denominator [L_hat] and numerator [O_hat] are concretely reduced
    via [CollectiveFloatBounds.linear_f32_reduce (ring_rotate r ...)],
    discharging [eps_L] and [eps_O] directly from
    [CollectiveFloatBounds.linear_ring_f32_allreduce_envelope]. *)
Theorem ring_attention_online_softmax_f32_ring_end_to_end :
  forall (r : nat) (exact_stats hat_stats : list rank_attn_stats) (w_hats : list R)
         (wl_partials wo_partials : list f32)
         (Y_hat eps_w eps_l eps_o eps_div : R),
    let W := length exact_stats in
    let M := ring_global_max (map rank_m exact_stats) in
    let ws := map (exact_rank_weight M) exact_stats in
    let ls := map rank_l exact_stats in
    let os := map rank_o exact_stats in
    let ls_hat := map rank_l hat_stats in
    let os_hat := map rank_o hat_stats in
    let L := sum_list_R (map (fun '(w, l) => w * l) (combine ws ls)) in
    let O := sum_list_R (map (fun '(w, o) => w * o) (combine ws os)) in
    let Y := O / L in
    let SL := sum_R_abs wl_partials in
    let SO := sum_R_abs wo_partials in
    let eps_L := atomic_f32_envelope (W - 1)%nat SL in
    let eps_O := atomic_f32_envelope (W - 1)%nat SO in
    let err_L := eps_w * sum_list_R_abs ls + INR W * (1 + eps_w) * eps_l + eps_L in
    let err_O := eps_w * sum_list_R_abs os + INR W * (1 + eps_w) * eps_o + eps_O in
    let L_f32 := linear_f32_reduce (ring_rotate r wl_partials) in
    let O_f32 := linear_f32_reduce (ring_rotate r wo_partials) in
    (1 <= W)%nat ->
    0 <= eps_w ->
    0 <= eps_l ->
    0 <= eps_o ->
    0 <= eps_div ->
    0 < L ->
    0 < L - err_L ->
    Forall (fun x => f32_is_finite x = true) wl_partials ->
    Forall (fun x => f32_is_finite x = true) wo_partials ->
    map f32_to_R wl_partials = map (fun '(wh, lh) => wh * lh) (combine w_hats ls_hat) ->
    map f32_to_R wo_partials = map (fun '(wh, oh) => wh * oh) (combine w_hats os_hat) ->
    length wl_partials = W ->
    length wo_partials = W ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (SL + eps_L) + eta_f32 < f32_max_R ->
    (1 + u_f32) * (SO + eps_O) + eta_f32 < f32_max_R ->
    Forall2 (fun sh se =>
      rank_m sh = rank_m se /\
      Rabs (rank_l sh - rank_l se) <= eps_l /\
      Rabs (rank_o sh - rank_o se) <= eps_o) hat_stats exact_stats ->
    Forall2 (fun wh w => Rabs (wh - w) <= eps_w) w_hats ws ->
    Rabs (Y_hat - f32_to_R O_f32 / f32_to_R L_f32) <= eps_div ->
    f32_is_finite L_f32 = true /\
    f32_is_finite O_f32 = true /\
    0 < f32_to_R L_f32 /\
    Rabs (Y_hat - Y) <= (err_O + Rabs Y * err_L) / (L - err_L) + eps_div.
Proof.
  intros r exact_stats hat_stats w_hats wl_partials wo_partials
         Y_hat eps_w eps_l eps_o eps_div
         W M ws ls os ls_hat os_hat L O Y SL SO eps_L eps_O err_L err_O L_f32 O_f32
         HW Hew Hel Heo Hdiv HL Hguard HfinL HfinO HmapL HmapO HlenL HlenO
         Hwu HnoovL HnoovO Hstats Hw HY_div.
  pose proof (linear_ring_f32_allreduce_envelope r wl_partials) as HringL.
  rewrite HlenL in HringL. fold SL eps_L L_f32 in HringL.
  destruct (HringL HW HfinL Hwu HnoovL) as [HL_fin HL_err].
  pose proof (linear_ring_f32_allreduce_envelope r wo_partials) as HringO.
  rewrite HlenO in HringO. fold SO eps_O O_f32 in HringO.
  destruct (HringO HW HfinO Hwu HnoovO) as [HO_fin HO_err].
  rewrite <- sum_list_R_map_f32, HmapL in HL_err.
  rewrite <- sum_list_R_map_f32, HmapO in HO_err.
  assert (HeL_nonneg : 0 <= eps_L).
  { unfold eps_L, atomic_f32_envelope.
    pose proof (gamma_f32_nonneg (W - 1)%nat Hwu).
    pose proof (sum_R_abs_nonneg wl_partials). fold SL in H0.
    pose proof (pos_INR (W - 1)%nat). pose proof eta_f32_pos.
    assert (Hinv : 0 < / (1 - INR (W - 1)%nat * u_f32)) by (apply Rinv_0_lt_compat; lra).
    assert (Hmid : 0 <= INR (W - 1)%nat * / (1 - INR (W - 1)%nat * u_f32)) by nra.
    unfold Rdiv. nra. }
  assert (HeO_nonneg : 0 <= eps_O).
  { unfold eps_O, atomic_f32_envelope.
    pose proof (gamma_f32_nonneg (W - 1)%nat Hwu).
    pose proof (sum_R_abs_nonneg wo_partials). fold SO in H0.
    pose proof (pos_INR (W - 1)%nat). pose proof eta_f32_pos.
    assert (Hinv : 0 < / (1 - INR (W - 1)%nat * u_f32)) by (apply Rinv_0_lt_compat; lra).
    assert (Hmid : 0 <= INR (W - 1)%nat * / (1 - INR (W - 1)%nat * u_f32)) by nra.
    unfold Rdiv. nra. }
  destruct (ring_attention_online_softmax_compose exact_stats hat_stats w_hats
              (f32_to_R L_f32) (f32_to_R O_f32) Y_hat
              eps_w eps_l eps_o eps_L eps_O eps_div
              Hew Hel Heo HeL_nonneg HeO_nonneg Hdiv HL Hguard
              Hstats Hw HL_err HO_err HY_div)
    as [HL_pos [_ HY_err]].
  repeat split; assumption.
Qed.

(** ** 6. Fused GEMM + AllReduce + RMSNorm End-to-End Error Composition *)

(** Sum of squares of a real vector. *)
Fixpoint sum_list_sq (xs : list R) : R :=
  match xs with
  | [] => 0
  | x :: rest => x * x + sum_list_sq rest
  end.

Lemma sum_list_sq_nonneg : forall xs, 0 <= sum_list_sq xs.
Proof.
  induction xs as [|x rest IH]; cbn; [lra | nra].
Qed.

Lemma nth_sq_le_sum_list_sq : forall xs i,
  (i < length xs)%nat ->
  nth i xs 0 * nth i xs 0 <= sum_list_sq xs.
Proof.
  induction xs as [|x rest IH]; intros i Hi; [cbn in Hi; lia|].
  destruct i as [|i']; cbn.
  - pose proof (sum_list_sq_nonneg rest). lra.
  - specialize (IH i' ltac:(cbn in Hi; lia)). nra.
Qed.

(** Elementary Cauchy-Schwarz inequality on lists:
    [(sum |x_i|)^2 <= D * sum (x_i^2)]. *)
Lemma sum_abs_sq_le_D_sum_sq : forall xs,
  sum_list_R_abs xs * sum_list_R_abs xs <= INR (length xs) * sum_list_sq xs.
Proof.
  induction xs as [|x rest IH]; cbn [sum_list_R_abs sum_list_sq length].
  - cbn [INR]. lra.
  - rewrite S_INR.
    set (n := INR (length rest)).
    set (A := sum_list_R_abs rest).
    set (Q := sum_list_sq rest).
    fold n A Q in IH.
    assert (Hx_sq : Rabs x * Rabs x = x * x).
    { rewrite <- Rabs_mult. rewrite Rabs_right; [reflexivity | nra]. }
    destruct (Nat.eq_dec (length rest) 0%nat) as [Hlen0 | Hlen_pos].
    + assert (Hnil : rest = []) by (destruct rest; [reflexivity | cbn in Hlen0; lia]).
      subst rest. unfold n, A, Q. cbn. nra.
    + assert (Hn_pos : 0 < n) by (unfold n; apply lt_0_INR; lia).
      assert (Hcs_aux : 0 <= n * (x * x) - 2 * Rabs x * A + Q).
      { assert (Hmul : 0 <= n * (n * (x * x) - 2 * Rabs x * A + Q)).
        { replace (n * (n * (x * x) - 2 * Rabs x * A + Q))
            with ((n * Rabs x - A) * (n * Rabs x - A) + (n * Q - A * A))
            by (rewrite <- Hx_sq; ring).
          pose proof (Rle_0_sqr (n * Rabs x - A)). unfold Rsqr in *. lra. }
        apply Rmult_le_reg_l with (r := n); [exact Hn_pos | rewrite Rmult_0_r; exact Hmul]. }
      nra.
Qed.

(** RMS denominator [q(x) = sqrt((sum x_i^2) / D + eps_rms)] and coordinate-wise
    unweighted RMSNorm [rmsnorm_coord x eps_rms i = x_i / q(x)]. *)
Definition rms_denom (x : list R) (eps_rms : R) : R :=
  sqrt (sum_list_sq x / INR (length x) + eps_rms).

Definition rmsnorm_coord (x : list R) (eps_rms : R) (i : nat) : R :=
  nth i x 0 / rms_denom x eps_rms.

Definition rmsnorm_weighted_coord (w x : list R) (eps_rms : R) (i : nat) : R :=
  nth i w 0 * rmsnorm_coord x eps_rms i.

Lemma rms_denom_ge_sqrt_eps : forall x eps_rms,
  (1 <= length x)%nat ->
  0 < eps_rms ->
  sqrt eps_rms <= rms_denom x eps_rms.
Proof.
  intros x eps_rms Hlen Heps.
  unfold rms_denom. apply sqrt_le_1_alt.
  assert (HD : 0 < INR (length x)) by (apply lt_0_INR; lia).
  pose proof (sum_list_sq_nonneg x).
  assert (0 <= sum_list_sq x / INR (length x)).
  { unfold Rdiv. apply Rmult_le_pos; [assumption | left; apply Rinv_0_lt_compat; exact HD]. }
  lra.
Qed.

Lemma rms_denom_pos : forall x eps_rms,
  (1 <= length x)%nat ->
  0 < eps_rms ->
  0 < rms_denom x eps_rms.
Proof.
  intros x eps_rms Hlen Heps.
  eapply Rlt_le_trans; [apply sqrt_lt_R0; exact Heps | apply rms_denom_ge_sqrt_eps; assumption].
Qed.

Lemma rms_denom_sq : forall x eps_rms,
  (1 <= length x)%nat ->
  0 < eps_rms ->
  rms_denom x eps_rms * rms_denom x eps_rms = sum_list_sq x / INR (length x) + eps_rms.
Proof.
  intros x eps_rms Hlen Heps. unfold rms_denom. apply sqrt_def.
  assert (HD : 0 < INR (length x)) by (apply lt_0_INR; lia).
  pose proof (sum_list_sq_nonneg x).
  assert (0 <= sum_list_sq x / INR (length x)).
  { unfold Rdiv. apply Rmult_le_pos; [assumption | left; apply Rinv_0_lt_compat; exact HD]. }
  lra.
Qed.

Lemma sum_abs_le_D_rms_denom : forall x eps_rms,
  (1 <= length x)%nat ->
  0 < eps_rms ->
  sum_list_R_abs x <= INR (length x) * rms_denom x eps_rms.
Proof.
  intros x eps_rms Hlen Heps.
  set (D := INR (length x)).
  assert (HD : 0 < D) by (unfold D; apply lt_0_INR; lia).
  pose proof (rms_denom_pos x eps_rms Hlen Heps) as Hq_pos.
  pose proof (rms_denom_sq x eps_rms Hlen Heps) as Hq_sq.
  fold D in Hq_sq.
  pose proof (sum_abs_sq_le_D_sum_sq x) as Hcs. fold D in Hcs.
  assert (Hsq_le : sum_list_R_abs x * sum_list_R_abs x <=
                   (D * rms_denom x eps_rms) * (D * rms_denom x eps_rms)).
  { assert (H1 : D * sum_list_sq x <= D * D * (sum_list_sq x / D + eps_rms)).
    { replace (D * D * (sum_list_sq x / D + eps_rms))
        with (D * sum_list_sq x + D * D * eps_rms) by (field; lra).
      nra. }
    replace ((D * rms_denom x eps_rms) * (D * rms_denom x eps_rms))
      with (D * D * (rms_denom x eps_rms * rms_denom x eps_rms)) by ring.
    rewrite Hq_sq. lra. }
  pose proof (sum_list_R_abs_nonneg_local x).
  fold D. set (B := D * rms_denom x eps_rms) in *.
  assert (HB : 0 <= B) by (unfold B; nra). nra.
Qed.

Lemma rms_denom_lipschitz_linf : forall x y eps_rms delta,
  (1 <= length x)%nat ->
  0 < eps_rms ->
  0 <= delta ->
  Forall2 (fun xi yi => Rabs (xi - yi) <= delta) x y ->
  Rabs (rms_denom y eps_rms - rms_denom x eps_rms) <= delta.
Proof.
  intros x y eps_rms delta Hlen Heps Hdel Hxy.
  assert (Hlen_eq : length x = length y) by (eapply Forall2_length; exact Hxy).
  assert (Hlen_y : (1 <= length y)%nat) by lia.
  set (D := INR (length x)).
  assert (HD : 0 < D) by (unfold D; apply lt_0_INR; lia).
  pose proof (rms_denom_pos x eps_rms Hlen Heps) as Hqx_pos.
  pose proof (rms_denom_pos y eps_rms Hlen_y Heps) as Hqy_pos.
  pose proof (rms_denom_sq x eps_rms Hlen Heps) as Hqx_sq.
  pose proof (rms_denom_sq y eps_rms Hlen_y Heps) as Hqy_sq.
  rewrite <- Hlen_eq in Hqy_sq. fold D in Hqx_sq, Hqy_sq.
  assert (Hdiff_sq : Rabs (sum_list_sq y - sum_list_sq x) <=
                     delta * (sum_list_R_abs y + sum_list_R_abs x)).
  { clear - Hxy Hdel.
    induction Hxy as [|xi yi xs ys Hdiff Hrest IH]; cbn [sum_list_sq sum_list_R_abs].
    - replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
    - replace ((yi * yi + sum_list_sq ys) - (xi * xi + sum_list_sq xs))
        with ((yi - xi) * (yi + xi) + (sum_list_sq ys - sum_list_sq xs)) by ring.
      eapply Rle_trans; [apply Rabs_triang|].
      rewrite Rabs_mult.
      assert (Hyx : Rabs (yi - xi) <= delta).
      { replace (yi - xi) with (- (xi - yi)) by ring. rewrite Rabs_Ropp. exact Hdiff. }
      assert (Hsum_abs : Rabs (yi + xi) <= Rabs yi + Rabs xi) by apply Rabs_triang.
      pose proof (Rabs_pos (yi - xi)). pose proof (Rabs_pos (yi + xi)).
      pose proof (Rabs_pos xi). pose proof (Rabs_pos yi).
      nra. }
  pose proof (sum_abs_le_D_rms_denom x eps_rms Hlen Heps) as Hax.
  pose proof (sum_abs_le_D_rms_denom y eps_rms Hlen_y Heps) as Hay.
  rewrite <- Hlen_eq in Hay. fold D in Hax, Hay.
  assert (Hq2_diff : Rabs (rms_denom y eps_rms * rms_denom y eps_rms -
                           rms_denom x eps_rms * rms_denom x eps_rms) <=
                     delta * (rms_denom y eps_rms + rms_denom x eps_rms)).
  { rewrite Hqy_sq, Hqx_sq.
    replace ((sum_list_sq y / D + eps_rms) - (sum_list_sq x / D + eps_rms))
      with ((sum_list_sq y - sum_list_sq x) / D) by (field; lra).
    unfold Rdiv. rewrite Rabs_mult, Rabs_inv.
    rewrite (Rabs_right D) by lra.
    apply Rmult_le_reg_r with (r := D); [exact HD|].
    rewrite Rmult_assoc, Rinv_l by lra.
    nra. }
  replace (rms_denom y eps_rms * rms_denom y eps_rms -
           rms_denom x eps_rms * rms_denom x eps_rms)
    with ((rms_denom y eps_rms - rms_denom x eps_rms) *
          (rms_denom y eps_rms + rms_denom x eps_rms)) in Hq2_diff by ring.
  rewrite Rabs_mult in Hq2_diff.
  rewrite (Rabs_right (rms_denom y eps_rms + rms_denom x eps_rms)) in Hq2_diff by lra.
  nra.
Qed.

Lemma rmsnorm_coord_abs_le_sqrt_D : forall x eps_rms i,
  (1 <= length x)%nat ->
  (i < length x)%nat ->
  0 < eps_rms ->
  Rabs (rmsnorm_coord x eps_rms i) <= sqrt (INR (length x)).
Proof.
  intros x eps_rms i Hlen Hi Heps.
  unfold rmsnorm_coord, Rdiv.
  pose proof (rms_denom_pos x eps_rms Hlen Heps) as Hq_pos.
  pose proof (rms_denom_sq x eps_rms Hlen Heps) as Hq_sq.
  rewrite Rabs_mult, Rabs_inv.
  rewrite (Rabs_right (rms_denom x eps_rms)) by lra.
  apply Rmult_le_reg_r with (r := rms_denom x eps_rms); [exact Hq_pos|].
  rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
  set (D := INR (length x)).
  fold D in Hq_sq.
  assert (HD : 0 < D) by (unfold D; apply lt_0_INR; lia).
  pose proof (nth_sq_le_sum_list_sq x i Hi) as Hnth.
  assert (Hsq_bound : Rabs (nth i x 0) * Rabs (nth i x 0) <=
                      (sqrt D * rms_denom x eps_rms) * (sqrt D * rms_denom x eps_rms)).
  { assert (Habs_sq : Rabs (nth i x 0) * Rabs (nth i x 0) = nth i x 0 * nth i x 0).
    { rewrite <- Rabs_mult, Rabs_right; [reflexivity | nra]. }
    rewrite Habs_sq.
    replace ((sqrt D * rms_denom x eps_rms) * (sqrt D * rms_denom x eps_rms))
      with ((sqrt D * sqrt D) * (rms_denom x eps_rms * rms_denom x eps_rms)) by ring.
    rewrite sqrt_def by lra. rewrite Hq_sq.
    replace (D * (sum_list_sq x / D + eps_rms)) with (sum_list_sq x + D * eps_rms)
      by (field; lra).
    nra. }
  pose proof (Rabs_pos (nth i x 0)).
  pose proof (sqrt_pos D).
  set (B := sqrt D * rms_denom x eps_rms) in *.
  assert (HB : 0 <= B) by (unfold B; nra). nra.
Qed.

(** Explicit concrete vector RMSNorm Lipschitz bound for arbitrary dimension
    [D = length x >= 1] and floor [eps_rms > 0]:
    if every coordinate satisfies [|x_i - y_i| <= delta], then every coordinate
    of [rmsnorm(x) = x / sqrt(mean(x^2) + eps_rms)] satisfies
    [|rmsnorm_i(x) - rmsnorm_i(y)| <= ((1 + sqrt D) / sqrt eps_rms) * delta]. *)
Theorem rmsnorm_lipschitz_bound :
  forall (x y : list R) (eps_rms delta : R) (i : nat),
    let D := length x in
    (1 <= D)%nat ->
    (i < D)%nat ->
    0 < eps_rms ->
    0 <= delta ->
    Forall2 (fun xi yi => Rabs (xi - yi) <= delta) x y ->
    Rabs (rmsnorm_coord x eps_rms i - rmsnorm_coord y eps_rms i) <=
      ((1 + sqrt (INR D)) / sqrt eps_rms) * delta.
Proof.
  intros x y eps_rms delta i D Hlen Hi Heps Hdel Hxy.
  assert (Hlen_eq : length x = length y) by (eapply Forall2_length; exact Hxy).
  assert (Hlen_y : (1 <= length y)%nat) by lia.
  assert (Hi_y : (i < length y)%nat) by lia.
  pose proof (rms_denom_pos x eps_rms Hlen Heps) as Hqx_pos.
  pose proof (rms_denom_pos y eps_rms Hlen_y Heps) as Hqy_pos.
  pose proof (rms_denom_ge_sqrt_eps x eps_rms Hlen Heps) as Hqx_ge.
  pose proof (sqrt_lt_R0 eps_rms Heps) as Hseps_pos.
  assert (Hcoord_diff : Rabs (nth i x 0 - nth i y 0) <= delta).
  { clear - Hxy Hi. revert i Hi.
    induction Hxy as [|xi yi xs ys Hdiff Hrest IH]; intros i Hi; [cbn in Hi; lia|].
    destruct i as [|i']; cbn; [exact Hdiff | apply IH; cbn in Hi; lia]. }
  pose proof (rms_denom_lipschitz_linf x y eps_rms delta Hlen Heps Hdel Hxy) as Hq_lip.
  pose proof (rmsnorm_coord_abs_le_sqrt_D y eps_rms i Hlen_y Hi_y Heps) as Hry_le.
  rewrite <- Hlen_eq in Hry_le. fold D in Hry_le.
  assert (Hident : rmsnorm_coord x eps_rms i - rmsnorm_coord y eps_rms i =
                   ((nth i x 0 - nth i y 0) +
                    rmsnorm_coord y eps_rms i * (rms_denom y eps_rms - rms_denom x eps_rms)) /
                   rms_denom x eps_rms).
  { unfold rmsnorm_coord. field. split; lra. }
  rewrite Hident. unfold Rdiv.
  rewrite Rabs_mult, Rabs_inv.
  rewrite (Rabs_right (rms_denom x eps_rms)) by lra.
  assert (Hnum : Rabs ((nth i x 0 - nth i y 0) +
                       rmsnorm_coord y eps_rms i * (rms_denom y eps_rms - rms_denom x eps_rms))
                 <= (1 + sqrt (INR D)) * delta).
  { eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_mult.
    pose proof (Rabs_pos (rmsnorm_coord y eps_rms i)).
    pose proof (Rabs_pos (rms_denom y eps_rms - rms_denom x eps_rms)).
    nra. }
  assert (Hinv_le : / rms_denom x eps_rms <= / sqrt eps_rms).
  { apply Rinv_le_contravar; assumption. }
  assert (Hinv_pos : 0 < / rms_denom x eps_rms) by (apply Rinv_0_lt_compat; exact Hqx_pos).
  pose proof (sqrt_pos (INR D)).
  eapply Rle_trans; [apply Rmult_le_compat_r; [left; exact Hinv_pos | exact Hnum]|].
  replace ((1 + sqrt (INR D)) * / sqrt eps_rms * delta)
    with ((1 + sqrt (INR D)) * delta * / sqrt eps_rms) by ring.
  apply Rmult_le_compat_l; [nra | exact Hinv_le].
Qed.

(** Weighted vector RMSNorm Lipschitz corollary with weight bound [|w_i| <= W_max]. *)
Corollary rmsnorm_weighted_lipschitz_bound :
  forall (w x y : list R) (eps_rms W_max delta : R) (i : nat),
    let D := length x in
    (1 <= D)%nat ->
    (i < D)%nat ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= delta ->
    Rabs (nth i w 0) <= W_max ->
    Forall2 (fun xi yi => Rabs (xi - yi) <= delta) x y ->
    Rabs (rmsnorm_weighted_coord w x eps_rms i - rmsnorm_weighted_coord w y eps_rms i) <=
      (W_max * ((1 + sqrt (INR D)) / sqrt eps_rms)) * delta.
Proof.
  intros w x y eps_rms W_max delta i D Hlen Hi Heps HW Hdel Hwi Hxy.
  unfold rmsnorm_weighted_coord.
  replace (nth i w 0 * rmsnorm_coord x eps_rms i - nth i w 0 * rmsnorm_coord y eps_rms i)
    with (nth i w 0 * (rmsnorm_coord x eps_rms i - rmsnorm_coord y eps_rms i)) by ring.
  rewrite Rabs_mult.
  pose proof (rmsnorm_lipschitz_bound x y eps_rms delta i Hlen Hi Heps Hdel Hxy) as Hlip.
  fold D in Hlip.
  rewrite Rmult_assoc.
  apply Rmult_le_compat; [apply Rabs_pos | apply Rabs_pos | exact Hwi | exact Hlip].
Qed.

(** Sharp scalar ([D = 1]) RMSNorm Lipschitz bound: for [f(x) = x / sqrt(x^2 + eps)]
    with [eps > 0], [|f(x) - f(y)| <= (1 / sqrt eps) * |x - y|]. *)
Theorem rmsnorm_scalar_lipschitz_bound :
  forall (x y eps_rms : R),
    0 < eps_rms ->
    Rabs (x / sqrt (x * x + eps_rms) - y / sqrt (y * y + eps_rms)) <=
      (1 / sqrt eps_rms) * Rabs (x - y).
Proof.
  intros x y eps_rms Heps.
  set (qx := sqrt (x * x + eps_rms)).
  set (qy := sqrt (y * y + eps_rms)).
  pose proof (sqrt_lt_R0 eps_rms Heps) as Hseps.
  assert (Hqx_ge : sqrt eps_rms <= qx) by (apply sqrt_le_1_alt; nra).
  assert (Hqy_ge : sqrt eps_rms <= qy) by (apply sqrt_le_1_alt; nra).
  assert (Hqx_pos : 0 < qx) by lra.
  assert (Hqy_pos : 0 < qy) by lra.
  assert (Hqx_sq : qx * qx = x * x + eps_rms) by (apply sqrt_def; nra).
  assert (Hqy_sq : qy * qy = y * y + eps_rms) by (apply sqrt_def; nra).
  assert (Hseps_sq : sqrt eps_rms * sqrt eps_rms = eps_rms) by (apply sqrt_def; lra).
  destruct (Rle_lt_dec 0 (x * y)) as [Hsame | Hopp].
  - (* Same sign or zero: multiply numerator and denominator by (x * qy + y * qx). *)
    destruct (Req_dec (x * qy + y * qx) 0) as [Hzero | Hnz].
    + assert (Hxy0 : x = 0 /\ y = 0).
      { destruct (Rle_lt_dec 0 x); destruct (Rle_lt_dec 0 y).
        - assert (x * qy = 0 /\ y * qx = 0) by nra. split; nra.
        - assert (x = 0) by nra. subst x. nra.
        - assert (y = 0) by nra. subst y. nra.
        - assert (x * qy < 0 /\ y * qx < 0) by nra. lra. }
      destruct Hxy0 as [-> ->].
      replace (0 / qx - 0 / qy) with 0 by (field; lra).
      rewrite Rabs_R0. pose proof (Rabs_pos (0 - 0)).
      assert (0 < 1 / sqrt eps_rms) by (unfold Rdiv; rewrite Rmult_1_l; apply Rinv_0_lt_compat; exact Hseps).
      nra.
    + assert (Hident : x / qx - y / qy =
                       eps_rms * (x - y) * (x + y) / (qx * qy * (x * qy + y * qx))).
      { assert (Hnum : (x * qy - y * qx) * (x * qy + y * qx) = eps_rms * (x - y) * (x + y)).
        { replace ((x * qy - y * qx) * (x * qy + y * qx))
            with (x * x * (qy * qy) - y * y * (qx * qx)) by ring.
          rewrite Hqx_sq, Hqy_sq. ring. }
        rewrite <- Hnum. field. repeat split; lra. }
      rewrite Hident. unfold Rdiv.
      rewrite Rabs_mult, Rabs_inv.
      rewrite 2!Rabs_mult.
      rewrite (Rabs_right eps_rms) by lra.
      assert (Habs_sum_eq : Rabs (x + y) = Rabs x + Rabs y).
      { destruct (Rle_lt_dec 0 x); destruct (Rle_lt_dec 0 y).
        - rewrite 3!Rabs_right by lra. ring.
        - assert (x = 0) by nra. subst x. rewrite Rabs_R0. ring_simplify (0 + y). ring.
        - assert (y = 0) by nra. subst y. rewrite Rabs_R0. ring_simplify (x + 0). ring.
        - rewrite 3!Rabs_left by lra. ring. }
      assert (Habs_den_eq : Rabs (x * qy + y * qx) = Rabs x * qy + Rabs y * qx).
      { destruct (Rle_lt_dec 0 x); destruct (Rle_lt_dec 0 y).
        - rewrite (Rabs_right (x * qy + y * qx)) by nra.
          rewrite (Rabs_right x), (Rabs_right y) by lra. ring.
        - assert (x = 0) by nra. subst x.
          replace (0 * qy + y * qx) with (y * qx) by ring.
          rewrite Rabs_R0, Rabs_mult, (Rabs_right qx) by lra. ring.
        - assert (y = 0) by nra. subst y.
          replace (x * qy + 0 * qx) with (x * qy) by ring.
          rewrite Rabs_R0, Rabs_mult, (Rabs_right qy) by lra. ring.
        - rewrite (Rabs_left (x * qy + y * qx)) by nra.
          rewrite (Rabs_left x), (Rabs_left y) by lra. ring. }
      assert (Hden_lb : sqrt eps_rms * eps_rms * Rabs (x + y) <=
                        Rabs (qx * qy * (x * qy + y * qx))).
      { rewrite Rabs_mult, (Rabs_right (qx * qy)) by nra.
        rewrite Habs_den_eq, Habs_sum_eq.
        assert (H1 : sqrt eps_rms * (Rabs x + Rabs y) <= Rabs x * qy + Rabs y * qx).
        { pose proof (Rabs_pos x). pose proof (Rabs_pos y). nra. }
        assert (H2 : eps_rms <= qx * qy) by nra.
        pose proof (Rabs_pos x). pose proof (Rabs_pos y).
        assert (0 <= sqrt eps_rms * (Rabs x + Rabs y)) by nra.
        nra. }
      assert (Hden_pos : 0 < Rabs (qx * qy * (x * qy + y * qx))).
      { apply Rabs_pos_lt. apply Rmult_integral_contrapositive_currified; [nra | exact Hnz]. }
      apply Rmult_le_reg_r with (r := Rabs (qx * qy * (x * qy + y * qx))); [exact Hden_pos|].
      rewrite Rmult_assoc, Rinv_l by lra. rewrite Rmult_1_r.
      apply Rmult_le_reg_r with (r := sqrt eps_rms); [exact Hseps|].
      replace (1 * / sqrt eps_rms * Rabs (x - y) * Rabs (qx * qy * (x * qy + y * qx)) * sqrt eps_rms)
        with (Rabs (x - y) * Rabs (qx * qy * (x * qy + y * qx))) by (field; lra).
      pose proof (Rabs_pos (x - y)).
      nra.
  - (* Opposite signs: |x / qx - y / qy| <= (|x| + |y|) / sqrt(eps) = |x - y| / sqrt(eps). *)
    assert (Habs_diff : Rabs x + Rabs y = Rabs (x - y)).
    { destruct (Rle_lt_dec 0 x); destruct (Rle_lt_dec 0 y); try nra.
      - rewrite (Rabs_right x), (Rabs_left y), (Rabs_right (x - y)) by lra. ring.
      - rewrite (Rabs_left x), (Rabs_right y), (Rabs_left (x - y)) by lra. ring. }
    unfold Rdiv.
    eapply Rle_trans; [apply Rabs_triang|].
    rewrite Rabs_Ropp, 2!Rabs_mult, 2!Rabs_inv.
    rewrite (Rabs_right qx), (Rabs_right qy) by lra.
    assert (Hix : / qx <= / sqrt eps_rms) by (apply Rinv_le_contravar; assumption).
    assert (Hiy : / qy <= / sqrt eps_rms) by (apply Rinv_le_contravar; assumption).
    pose proof (Rabs_pos x). pose proof (Rabs_pos y).
    rewrite <- Habs_diff. nra.
Qed.

(** Fused GEMM + AllReduce + RMSNorm End-to-End Error Composition:
    Composes Tier-2 per-rank GEMM error [eps_gemm], Tier-3 AllReduce error
    [(eps_coll, delta_coll)] via [CollectiveFloatBounds.gemm_collective_error_compose],
    and RMSNorm with floor [eps_rms > 0], weight bound [W_max], Lipschitz
    constant [L_rms] (e.g., [W_max * ((1 + sqrt (INR D)) / sqrt eps_rms)]),
    and epilogue rounding error [eps_norm_op]. *)
Theorem gemm_allreduce_rmsnorm_error_compose :
  forall (exact computed : list R)
         (reduced y_norm_ideal y_exact y_hat : R)
         (eps_gemm eps_coll delta_coll eps_rms W_max L_rms eps_norm_op : R),
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= L_rms ->
    0 <= eps_norm_op ->
    Forall2 (fun c e => Rabs (c - e) <= eps_gemm) computed exact ->
    Rabs (reduced - sum_list_R computed) <= eps_coll * sum_list_R_abs computed + delta_coll ->
    Rabs (y_norm_ideal - y_exact) <= L_rms * Rabs (reduced - sum_list_R exact) ->
    Rabs (y_hat - y_norm_ideal) <= eps_norm_op ->
    let W := length exact in
    Rabs (y_hat - y_exact) <=
      L_rms * ((1 + eps_coll) * (INR W * eps_gemm) +
               eps_coll * sum_list_R_abs exact + delta_coll) + eps_norm_op.
Proof.
  intros exact computed reduced y_norm_ideal y_exact y_hat
         eps_gemm eps_coll delta_coll eps_rms W_max L_rms eps_norm_op
         Heg Hec Hdc Herms HW HLrms Henop Hloc Hcoll Hlip Hrnd W.
  pose proof (gemm_collective_error_compose exact computed reduced eps_gemm eps_coll delta_coll
                Heg Hec Hdc Hloc Hcoll) as Hga.
  fold W in Hga.
  replace (y_hat - y_exact) with ((y_hat - y_norm_ideal) + (y_norm_ideal - y_exact)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  nra.
Qed.

(** Fully instantiated vector GEMM + AllReduce + Weighted RMSNorm end-to-end
    theorem plugging [rmsnorm_weighted_lipschitz_bound] directly into
    [gemm_collective_error_compose] for all [D] hidden coordinates simultaneously. *)
Theorem gemm_allreduce_rmsnorm_vector_end_to_end :
  forall (W : nat) (w x_exact x_reduced y_hat : list R)
         (S_exact_max eps_gemm eps_coll delta_coll eps_rms W_max eps_norm_op : R)
         (i : nat),
    let D := length x_exact in
    let L_rms := W_max * ((1 + sqrt (INR D)) / sqrt eps_rms) in
    let delta_ga := (1 + eps_coll) * (INR W * eps_gemm) +
                    eps_coll * S_exact_max + delta_coll in
    (1 <= D)%nat ->
    (i < D)%nat ->
    0 <= S_exact_max ->
    0 <= eps_gemm ->
    0 <= eps_coll ->
    0 <= delta_coll ->
    0 < eps_rms ->
    0 <= W_max ->
    0 <= eps_norm_op ->
    Rabs (nth i w 0) <= W_max ->
    (* Each coordinate [j] of [x_reduced] comes from a [W]-rank GEMM+AllReduce
       with exact-partial L1 mass at most [S_exact_max]. *)
    Forall2 (fun red ex =>
      exists exact_ranks computed_ranks : list R,
        length exact_ranks = W /\
        sum_list_R exact_ranks = ex /\
        sum_list_R_abs exact_ranks <= S_exact_max /\
        Forall2 (fun c e => Rabs (c - e) <= eps_gemm) computed_ranks exact_ranks /\
        Rabs (red - sum_list_R computed_ranks) <=
          eps_coll * sum_list_R_abs computed_ranks + delta_coll) x_reduced x_exact ->
    Rabs (nth i y_hat 0 - rmsnorm_weighted_coord w x_reduced eps_rms i) <= eps_norm_op ->
    Rabs (nth i y_hat 0 - rmsnorm_weighted_coord w x_exact eps_rms i) <=
      L_rms * delta_ga + eps_norm_op.
Proof.
  intros W w x_exact x_reduced y_hat S_exact_max eps_gemm eps_coll delta_coll
         eps_rms W_max eps_norm_op i D L_rms delta_ga
         HD Hi HS Heg Hec Hdc Herms HW Henop Hwi Hcoords Hrnd.
  assert (Hdelta_nonneg : 0 <= delta_ga).
  { unfold delta_ga. pose proof (pos_INR W).
    assert (0 <= INR W * eps_gemm) by nra. nra. }
  assert (Hlinf : Forall2 (fun ex red => Rabs (ex - red) <= delta_ga) x_exact x_reduced).
  { clear - Hcoords Heg Hec Hdc HS.
    induction Hcoords as [|red ex reds exs [er [cr [Hlen [Hsum [Hmass [Hloc Hcoll]]]]]] _ IH].
    - constructor.
    - constructor; [|exact IH].
      pose proof (gemm_collective_error_compose er cr red eps_gemm eps_coll delta_coll
                    Heg Hec Hdc Hloc Hcoll) as Hga.
      rewrite Hlen, Hsum in Hga.
      replace (ex - red) with (- (red - ex)) by ring.
      rewrite Rabs_Ropp. unfold delta_ga. nra. }
  pose proof (rmsnorm_weighted_lipschitz_bound w x_exact x_reduced eps_rms W_max delta_ga i
                HD Hi Herms HW Hdelta_nonneg Hwi Hlinf) as Hlip.
  fold D L_rms in Hlip.
  replace (nth i y_hat 0 - rmsnorm_weighted_coord w x_exact eps_rms i)
    with ((nth i y_hat 0 - rmsnorm_weighted_coord w x_reduced eps_rms i) +
          - (rmsnorm_weighted_coord w x_exact eps_rms i -
             rmsnorm_weighted_coord w x_reduced eps_rms i)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_Ropp. lra.
Qed.
