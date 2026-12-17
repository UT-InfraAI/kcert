(** * Multi-GPU Collective IEEE 754 Binary32 Reduction Error Envelopes (Layer 1 Analysis)

    Lifts [Kcert.Analyses.numerics.AtomicFloatReduction] to [W]-GPU collective
    reductions via Flocq:

    1. Exact zero-accumulator identity ([f32_add_zero_l]) so [W] concurrent
       [atom.add.sys.global.f32] updates onto a zero-initialized buffer incur
       at most [W - 1] rounding steps.
    2. General binary reduction trees ([f32_red_tree]) with unified Higham
       depth-[d] / [m]-operation envelope:
         [tree_f32_envelope d m S = gamma_f32 d * S + (INR m / (1 - INR d * u_f32)) * eta_f32].
    3. Non-deterministic concurrent [atom.add.sys.global.f32] across [W] GPUs
       ([multigpu_atomic_f32_allreduce_envelope]): ANY arrival interleaving
       AND ANY reduction tree over [W] finite per-rank FP32 partial values
       lies within [atomic_f32_envelope (W - 1) (sum_R_abs xs)].
    4. Canonical balanced binary-tree AllReduce ([balanced_tree_f32_allreduce_envelope],
       [pow2_tree_f32_allreduce_envelope]) achieving the tighter depth bound
       [gamma_f32 (Nat.log2_up W) * sum_R_abs xs] (exact [gamma_f32 k] for
       [W = 2^k]), and canonical linear ring / two-shot AllReduce / ReduceScatter
       ([linear_ring_f32_allreduce_envelope]) achieving [gamma_f32 (W - 1) * sum_R_abs xs].
    5. End-to-end Tier 2 compute + Tier 3 collective error composition
       ([gemm_collective_error_compose], [gemm_atomic_f32_allreduce_end_to_end],
       [gemm_tree_f32_allreduce_end_to_end]) with explicit gradual-underflow /
       FTZ allowance.

    Strictly Rank 1 ([Kcert.Analyses]). Zero custom axioms (at most KCert's 4
    standard Reals/Flocq axioms audited under [ci/floating_foundation_policy.json]).
    Zero Admitted. *)

From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Flocq.Prop Require Import Relative.
From Kcert.Analyses.numerics Require Import AtomicFloatReduction.
Import ListNotations.
Open Scope R_scope.

(** ** 1. Binary32 Zero Accumulator and Exact First Addition *)

Definition f32_zero : f32 := Binary.B754_zero 24 128 false.

(** Single-precision FTZ flush threshold (minimum positive normal [2^-126])
    contrasted with IEEE 754 gradual-underflow half-subnormal floor [eta_f32 = 2^-150]. *)
Definition ftz_f32 : R := bpow radix2 (-126).

Lemma ftz_f32_pos : 0 < ftz_f32.
Proof. unfold ftz_f32. apply bpow_gt_0. Qed.

Lemma eta_f32_le_ftz_f32 : eta_f32 <= ftz_f32.
Proof. unfold eta_f32, ftz_f32. apply bpow_le. lia. Qed.

Lemma f32_zero_finite : f32_is_finite f32_zero = true.
Proof. reflexivity. Qed.

Lemma f32_zero_to_R : f32_to_R f32_zero = 0.
Proof. reflexivity. Qed.

Lemma f32_add_zero_l : forall x : f32,
  f32_is_finite x = true ->
  f32_is_finite (f32_add f32_zero x) = true /\
  f32_to_R (f32_add f32_zero x) = f32_to_R x.
Proof.
  intros x Hfin.
  pose proof (Binary.Bplus_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax
                (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE f32_zero x eq_refl Hfin) as Hbp.
  change (Binary.B2R 24 128 f32_zero) with 0 in Hbp.
  rewrite Rplus_0_l in Hbp.
  assert (Hgen : Generic_fmt.generic_format radix2 (SpecFloat.fexp 24 128) (Binary.B2R 24 128 x)).
  { apply Binary.generic_format_B2R. }
  assert (Hrnd : round radix2 (SpecFloat.fexp 24 128)
                   (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
                   (Binary.B2R 24 128 x) = Binary.B2R 24 128 x).
  { apply Generic_fmt.round_generic; [typeclasses eauto | exact Hgen]. }
  rewrite Hrnd in Hbp.
  assert (Hlt : Rabs (Binary.B2R 24 128 x) < bpow radix2 128).
  { apply Binary.abs_B2R_lt_emax. }
  rewrite Rlt_bool_true in Hbp by exact Hlt.
  destruct Hbp as [Hb2r [Hbfin _]].
  split; [exact Hbfin | exact Hb2r].
Qed.

Lemma sum_R_app : forall xs ys, sum_R (xs ++ ys) = sum_R xs + sum_R ys.
Proof.
  induction xs as [|x rest IH]; intros ys; cbn; [lra|].
  rewrite IH. ring.
Qed.

Lemma sum_R_abs_app : forall xs ys, sum_R_abs (xs ++ ys) = sum_R_abs xs + sum_R_abs ys.
Proof.
  induction xs as [|x rest IH]; intros ys; cbn; [lra|].
  rewrite IH. ring.
Qed.

(** ** 2. General Binary Reduction Trees and Unified Depth-[d] Higham Envelope *)

Inductive f32_red_tree : Type :=
| TLeaf (x : f32)
| TNode (l r : f32_red_tree).

Fixpoint tree_eval (t : f32_red_tree) : f32 :=
  match t with
  | TLeaf x => x
  | TNode l r => f32_add (tree_eval l) (tree_eval r)
  end.

Fixpoint tree_leaves (t : f32_red_tree) : list f32 :=
  match t with
  | TLeaf x => [x]
  | TNode l r => tree_leaves l ++ tree_leaves r
  end.

Fixpoint tree_depth (t : f32_red_tree) : nat :=
  match t with
  | TLeaf _ => 0%nat
  | TNode l r => S (Nat.max (tree_depth l) (tree_depth r))
  end.

Fixpoint tree_internal_nodes (t : f32_red_tree) : nat :=
  match t with
  | TLeaf _ => 0%nat
  | TNode l r => S (tree_internal_nodes l + tree_internal_nodes r)
  end.

Lemma tree_leaves_length_succ : forall t,
  length (tree_leaves t) = S (tree_internal_nodes t).
Proof.
  induction t as [x | l IHl r IHr]; cbn; [reflexivity|].
  rewrite length_app, IHl, IHr. lia.
Qed.

Lemma tree_internal_nodes_eq : forall t,
  tree_internal_nodes t = (length (tree_leaves t) - 1)%nat.
Proof.
  intro t. rewrite tree_leaves_length_succ. lia.
Qed.

Lemma tree_depth_le_internal_nodes : forall t,
  (tree_depth t <= tree_internal_nodes t)%nat.
Proof.
  induction t as [x | l IHl r IHr]; cbn; lia.
Qed.

(** Exact inductive tree error bound for depth [d], [m] additions, and absolute mass [S]:
    [((1 + u)^d - 1) * S + (1 + u)^d * m * eta]. *)
Definition tree_f32_rec_bound (d m : nat) (S : R) : R :=
  ((1 + u_f32) ^ d - 1) * S + (1 + u_f32) ^ d * INR m * eta_f32.

(** Higham depth-[d] collective FP32 error envelope for [m] additions and mass [S]:
    [gamma_f32 d * S + (INR m / (1 - INR d * u_f32)) * eta_f32]. *)
Definition tree_f32_envelope (d m : nat) (S : R) : R :=
  gamma_f32 d * S + (INR m / (1 - INR d * u_f32)) * eta_f32.

Lemma tree_f32_envelope_diag : forall n S,
  tree_f32_envelope n n S = atomic_f32_envelope n S.
Proof.
  intros n S. reflexivity.
Qed.

Lemma pow_1_plus_u_ge_1 : forall d, 1 <= (1 + u_f32) ^ d.
Proof.
  pose proof u_f32_pos.
  induction d as [|d IH]; cbn [pow]; [lra|nra].
Qed.

Lemma pow_1_plus_u_mono : forall d1 d2,
  (d1 <= d2)%nat -> (1 + u_f32) ^ d1 <= (1 + u_f32) ^ d2.
Proof.
  intros d1 d2 Hle.
  pose proof u_f32_pos.
  induction Hle as [|m Hle IH]; [lra|].
  cbn [pow]. pose proof (pow_1_plus_u_ge_1 m). nra.
Qed.

Lemma tree_f32_rec_bound_nonneg : forall d m S,
  0 <= S -> 0 <= tree_f32_rec_bound d m S.
Proof.
  intros d m S HS. unfold tree_f32_rec_bound.
  pose proof (pow_1_plus_u_ge_1 d).
  pose proof (pos_INR m).
  pose proof eta_f32_pos.
  assert (0 <= (1 + u_f32) ^ d * INR m) by nra.
  nra.
Qed.

Lemma tree_f32_rec_bound_mono : forall d1 d2 m1 m2 S1 S2,
  (d1 <= d2)%nat -> (m1 <= m2)%nat -> 0 <= S1 -> S1 <= S2 ->
  tree_f32_rec_bound d1 m1 S1 <= tree_f32_rec_bound d2 m2 S2.
Proof.
  intros d1 d2 m1 m2 S1 S2 Hd Hm HS1 HS.
  unfold tree_f32_rec_bound.
  pose proof (pow_1_plus_u_mono d1 d2 Hd) as Hpow.
  pose proof (pow_1_plus_u_ge_1 d1) as Hge1.
  pose proof (pow_1_plus_u_ge_1 d2) as Hge2.
  pose proof (le_INR m1 m2 Hm) as Hminr.
  pose proof (pos_INR m1) as Hm1.
  pose proof eta_f32_pos as Heta.
  assert (H1 : ((1 + u_f32) ^ d1 - 1) * S1 <= ((1 + u_f32) ^ d2 - 1) * S2) by nra.
  assert (H2 : (1 + u_f32) ^ d1 * INR m1 * eta_f32 <= (1 + u_f32) ^ d2 * INR m2 * eta_f32).
  { apply Rmult_le_compat_r; [lra|]. nra. }
  lra.
Qed.

Lemma tree_f32_rec_le_envelope : forall d m S,
  0 <= S ->
  INR d * u_f32 < 1 ->
  tree_f32_rec_bound d m S <= tree_f32_envelope d m S.
Proof.
  intros d m S HS Hdu.
  unfold tree_f32_rec_bound, tree_f32_envelope, gamma_f32.
  pose proof u_f32_pos as Hu.
  pose proof eta_f32_pos as Heta.
  pose proof (pos_INR m) as Hm.
  pose proof (higham_pow_bound d u_f32 (Rlt_le _ _ Hu)) as Hpow.
  assert (Hden : 0 < 1 - INR d * u_f32) by lra.
  assert (H1 : (1 + u_f32) ^ d - 1 <= (INR d * u_f32) / (1 - INR d * u_f32)).
  { apply Rmult_le_reg_r with (r := 1 - INR d * u_f32); [exact Hden|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra. nra. }
  assert (H2 : (1 + u_f32) ^ d <= / (1 - INR d * u_f32)).
  { apply Rmult_le_reg_r with (r := 1 - INR d * u_f32); [exact Hden|].
    rewrite Rinv_l by lra. lra. }
  assert (Hterm1 : ((1 + u_f32) ^ d - 1) * S <= (INR d * u_f32) / (1 - INR d * u_f32) * S) by nra.
  assert (Hterm2 : (1 + u_f32) ^ d * INR m * eta_f32 <= INR m / (1 - INR d * u_f32) * eta_f32).
  { unfold Rdiv.
    replace (INR m * / (1 - INR d * u_f32) * eta_f32)
      with (/ (1 - INR d * u_f32) * INR m * eta_f32) by ring.
    apply Rmult_le_compat_r; [lra|].
    apply Rmult_le_compat_r; [exact Hm | exact H2]. }
  lra.
Qed.

Lemma gamma_f32_nonneg : forall n,
  INR n * u_f32 < 1 -> 0 <= gamma_f32 n.
Proof.
  intros n Hnu. unfold gamma_f32, Rdiv.
  pose proof (pos_INR n). pose proof u_f32_pos.
  apply Rmult_le_pos; [nra | left; apply Rinv_0_lt_compat; lra].
Qed.

Lemma gamma_f32_mono : forall n1 n2,
  (n1 <= n2)%nat -> INR n2 * u_f32 < 1 ->
  gamma_f32 n1 <= gamma_f32 n2.
Proof.
  intros n1 n2 Hle Hn2.
  pose proof (le_INR n1 n2 Hle) as HleR.
  pose proof u_f32_pos as Hu.
  assert (Hden1 : 0 < 1 - INR n1 * u_f32) by nra.
  assert (Hden2 : 0 < 1 - INR n2 * u_f32) by lra.
  unfold gamma_f32, Rdiv.
  apply Rmult_le_reg_r with (r := (1 - INR n1 * u_f32) * (1 - INR n2 * u_f32)); [nra|].
  replace (INR n1 * u_f32 * / (1 - INR n1 * u_f32) * ((1 - INR n1 * u_f32) * (1 - INR n2 * u_f32)))
    with (INR n1 * u_f32 * (1 - INR n2 * u_f32))
    by (field; lra).
  replace (INR n2 * u_f32 * / (1 - INR n2 * u_f32) * ((1 - INR n1 * u_f32) * (1 - INR n2 * u_f32)))
    with (INR n2 * u_f32 * (1 - INR n1 * u_f32))
    by (field; lra).
  nra.
Qed.

Lemma tree_f32_envelope_mono_depth : forall d1 d2 m S,
  (d1 <= d2)%nat -> 0 <= S -> INR d2 * u_f32 < 1 ->
  tree_f32_envelope d1 m S <= tree_f32_envelope d2 m S.
Proof.
  intros d1 d2 m S Hd HS Hd2.
  unfold tree_f32_envelope.
  pose proof (gamma_f32_mono d1 d2 Hd Hd2) as Hgam.
  pose proof (le_INR d1 d2 Hd) as HdR.
  pose proof u_f32_pos as Hu.
  pose proof eta_f32_pos as Heta.
  pose proof (pos_INR m) as Hm.
  assert (Hden1 : 0 < 1 - INR d1 * u_f32) by nra.
  assert (Hden2 : 0 < 1 - INR d2 * u_f32) by lra.
  assert (Hinv : / (1 - INR d1 * u_f32) <= / (1 - INR d2 * u_f32)).
  { apply Rinv_le_contravar; nra. }
  assert (Hm_inv : INR m * / (1 - INR d1 * u_f32) <= INR m * / (1 - INR d2 * u_f32)) by nra.
  unfold Rdiv. nra.
Qed.

(** Core inductive proof for ANY binary reduction tree [t]. *)
Theorem f32_red_tree_rec_bound : forall t,
  Forall (fun x => f32_is_finite x = true) (tree_leaves t) ->
  let Sabs := sum_R_abs (tree_leaves t) in
  let d := tree_depth t in
  let m := tree_internal_nodes t in
  (1 + u_f32) * (Sabs + tree_f32_rec_bound d m Sabs) + eta_f32 < f32_max_R ->
  f32_is_finite (tree_eval t) = true /\
  Rabs (f32_to_R (tree_eval t) - sum_R (tree_leaves t)) <= tree_f32_rec_bound d m Sabs.
Proof.
  induction t as [x | l IHl r IHr]; intros Hfin Sabs d m Hnoov.
  - cbn [tree_eval tree_leaves tree_depth tree_internal_nodes sum_R] in *.
    inversion Hfin as [|? ? Hx _]; subst.
    split; [exact Hx|].
    replace (f32_to_R x - (f32_to_R x + 0)) with 0 by ring.
    rewrite Rabs_R0.
    apply tree_f32_rec_bound_nonneg. apply sum_R_abs_nonneg.
  - cbn [tree_leaves] in Hfin.
    apply Forall_app in Hfin as [Hfin_l Hfin_r].
    set (Sl := sum_R_abs (tree_leaves l)).
    set (Sr := sum_R_abs (tree_leaves r)).
    set (dl := tree_depth l).
    set (dr := tree_depth r).
    set (ml := tree_internal_nodes l).
    set (mr := tree_internal_nodes r).
    assert (HS_eq : Sabs = Sl + Sr) by (unfold Sabs, Sl, Sr; cbn; apply sum_R_abs_app).
    assert (HSl_nonneg : 0 <= Sl) by apply sum_R_abs_nonneg.
    assert (HSr_nonneg : 0 <= Sr) by apply sum_R_abs_nonneg.
    assert (Hd_eq : d = S (Nat.max dl dr)) by reflexivity.
    assert (Hm_eq : m = S (ml + mr)) by reflexivity.
    pose proof u_f32_pos as Hu.
    pose proof eta_f32_pos as Heta.
    assert (Hnoov_l : (1 + u_f32) * (Sl + tree_f32_rec_bound dl ml Sl) + eta_f32 < f32_max_R).
    { assert (Hmon : tree_f32_rec_bound dl ml Sl <= tree_f32_rec_bound d m Sabs).
      { apply tree_f32_rec_bound_mono; [lia | lia | exact HSl_nonneg | lra]. }
      nra. }
    assert (Hnoov_r : (1 + u_f32) * (Sr + tree_f32_rec_bound dr mr Sr) + eta_f32 < f32_max_R).
    { assert (Hmon : tree_f32_rec_bound dr mr Sr <= tree_f32_rec_bound d m Sabs).
      { apply tree_f32_rec_bound_mono; [lia | lia | exact HSr_nonneg | lra]. }
      nra. }
    destruct (IHl Hfin_l Hnoov_l) as [Hvl Herr_l].
    destruct (IHr Hfin_r Hnoov_r) as [Hvr Herr_r].
    fold Sl dl ml in Herr_l.
    fold Sr dr mr in Herr_r.
    set (dmax := Nat.max dl dr).
    assert (Herr_l' : Rabs (f32_to_R (tree_eval l) - sum_R (tree_leaves l)) <=
                      tree_f32_rec_bound dmax ml Sl).
    { eapply Rle_trans; [exact Herr_l|].
      apply tree_f32_rec_bound_mono; [lia | lia | exact HSl_nonneg | lra]. }
    assert (Herr_r' : Rabs (f32_to_R (tree_eval r) - sum_R (tree_leaves r)) <=
                      tree_f32_rec_bound dmax mr Sr).
    { eapply Rle_trans; [exact Herr_r|].
      apply tree_f32_rec_bound_mono; [lia | lia | exact HSr_nonneg | lra]. }
    set (s := f32_to_R (tree_eval l) + f32_to_R (tree_eval r)).
    set (E := sum_R (tree_leaves l) + sum_R (tree_leaves r)).
    assert (HE_eq : sum_R (tree_leaves (TNode l r)) = E) by (cbn; apply sum_R_app).
    assert (Hsum_err : Rabs (s - E) <= tree_f32_rec_bound dmax (ml + mr) Sabs).
    { replace (s - E) with ((f32_to_R (tree_eval l) - sum_R (tree_leaves l)) +
                            (f32_to_R (tree_eval r) - sum_R (tree_leaves r))) by (unfold s, E; ring).
      eapply Rle_trans; [apply Rabs_triang|].
      eapply Rle_trans; [apply Rplus_le_compat; [exact Herr_l' | exact Herr_r']|].
      unfold tree_f32_rec_bound. rewrite plus_INR, HS_eq. lra. }
    assert (Habs_E : Rabs E <= Sabs).
    { unfold E. eapply Rle_trans; [apply Rabs_triang|].
      pose proof (sum_R_le_sum_R_abs (tree_leaves l)).
      pose proof (sum_R_le_sum_R_abs (tree_leaves r)).
      fold Sl in H. fold Sr in H0. lra. }
    assert (Habs_s : Rabs s <= Sabs + tree_f32_rec_bound dmax (ml + mr) Sabs).
    { replace s with ((s - E) + E) by ring.
      eapply Rle_trans; [apply Rabs_triang | lra]. }
    set (rnd := round radix2 (SpecFloat.fexp 24 128)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) s).
    pose proof (f32_round_error s) as Hrnd_err.
    fold rnd in Hrnd_err.
    assert (Hrnd_abs : Rabs rnd < f32_max_R).
    { assert (Htri : Rabs rnd <= Rabs s + Rabs (rnd - s)).
      { replace rnd with (s + (rnd - s)) at 1 by ring. apply Rabs_triang. }
      assert (Hmon : tree_f32_rec_bound dmax (ml + mr) Sabs <= tree_f32_rec_bound d m Sabs).
      { apply tree_f32_rec_bound_mono; [lia | lia | lra | lra]. }
      nra. }
    pose proof (Binary.Bplus_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax
                  (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE
                  (tree_eval l) (tree_eval r) Hvl Hvr) as Hbp.
    fold f32_to_R in Hbp. fold s in Hbp. fold rnd in Hbp. fold f32_max_R in Hbp.
    rewrite Rlt_bool_true in Hbp by exact Hrnd_abs.
    destruct Hbp as [Hb2r [Hbfin _]].
    split; [exact Hbfin|].
    rewrite HE_eq.
    change (f32_to_R (tree_eval (TNode l r)))
      with (Binary.B2R 24 128 (Binary.Bplus 24 128 f32_prec_gt_0 f32_prec_lt_emax
              (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE (tree_eval l) (tree_eval r))).
    rewrite Hb2r.
    change (round radix2 (SpecFloat.fexp 24 128)
              (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (Binary.B2R 24 128 (tree_eval l) + Binary.B2R 24 128 (tree_eval r))) with rnd.
    replace (rnd - E) with ((rnd - s) + (s - E)) by ring.
    eapply Rle_trans; [apply Rabs_triang|].
    assert (Hstep_alg :
      u_f32 * (Sabs + tree_f32_rec_bound dmax (ml + mr) Sabs) + eta_f32 +
      tree_f32_rec_bound dmax (ml + mr) Sabs <= tree_f32_rec_bound d m Sabs).
    { rewrite Hd_eq, Hm_eq. fold dmax. unfold tree_f32_rec_bound.
      cbn [pow]. rewrite S_INR.
      pose proof (pow_1_plus_u_ge_1 dmax).
      assert (H1u : 1 <= (1 + u_f32) * (1 + u_f32) ^ dmax) by nra.
      assert (Hdiff :
        (((1 + u_f32) * (1 + u_f32) ^ dmax - 1) * Sabs +
         (1 + u_f32) * (1 + u_f32) ^ dmax * (INR (ml + mr) + 1) * eta_f32) -
        (u_f32 * (Sabs + (((1 + u_f32) ^ dmax - 1) * Sabs + (1 + u_f32) ^ dmax * INR (ml + mr) * eta_f32)) +
         eta_f32 + (((1 + u_f32) ^ dmax - 1) * Sabs + (1 + u_f32) ^ dmax * INR (ml + mr) * eta_f32)) =
        ((1 + u_f32) * (1 + u_f32) ^ dmax - 1) * eta_f32) by ring.
      assert (Hpos : 0 <= ((1 + u_f32) * (1 + u_f32) ^ dmax - 1) * eta_f32) by nra.
      lra. }
    nra.
Qed.

(** Depth-[d] Higham envelope for any binary reduction tree whose leaves are a
    permutation of [xs]. *)
Theorem f32_red_tree_depth_envelope :
  forall (xs : list f32) (t : f32_red_tree) (d_cap : nat),
    Permutation xs (tree_leaves t) ->
    Forall (fun x => f32_is_finite x = true) xs ->
    (tree_depth t <= d_cap)%nat ->
    let W := length xs in
    let S := sum_R_abs xs in
    INR d_cap * u_f32 < 1 ->
    (1 + u_f32) * (S + tree_f32_envelope d_cap (W - 1)%nat S) + eta_f32 < f32_max_R ->
    f32_is_finite (tree_eval t) = true /\
    Rabs (f32_to_R (tree_eval t) - sum_R xs) <= tree_f32_envelope d_cap (W - 1)%nat S.
Proof.
  intros xs t d_cap Hperm Hfin Hdcap W S Hdu Hnoov.
  assert (Hfin_t : Forall (fun x => f32_is_finite x = true) (tree_leaves t))
    by (eapply Permutation_Forall; eassumption).
  assert (Hlen : length (tree_leaves t) = W)
    by (unfold W; symmetry; apply Permutation_length; exact Hperm).
  assert (Hm : tree_internal_nodes t = (W - 1)%nat)
    by (rewrite tree_internal_nodes_eq, Hlen; reflexivity).
  assert (HS_eq : sum_R_abs (tree_leaves t) = S)
    by (unfold S; symmetry; apply sum_R_abs_perm; exact Hperm).
  assert (HS_nonneg : 0 <= S) by (unfold S; apply sum_R_abs_nonneg).
  assert (Hrec_le : tree_f32_rec_bound (tree_depth t) (tree_internal_nodes t) S <=
                    tree_f32_envelope d_cap (W - 1)%nat S).
  { rewrite Hm.
    eapply Rle_trans; [apply tree_f32_rec_bound_mono with (d2 := d_cap) (m2 := (W - 1)%nat) (S2 := S);
                       [exact Hdcap | lia | exact HS_nonneg | lra]|].
    apply tree_f32_rec_le_envelope; assumption. }
  pose proof u_f32_pos.
  destruct (f32_red_tree_rec_bound t Hfin_t) as [Hft Herr].
  - rewrite HS_eq. nra.
  - split; [exact Hft|].
    rewrite (sum_R_perm xs (tree_leaves t) Hperm).
    rewrite HS_eq in Herr.
    eapply Rle_trans; [exact Herr | exact Hrec_le].
Qed.

(** ** 3. Multi-GPU Concurrent [atom.add.sys.global.f32] AllReduce Envelope *)

Theorem multigpu_atomic_f32_allreduce_envelope :
  forall (xs : list f32),
    let W := length xs in
    let S := sum_R_abs xs in
    (1 <= W)%nat ->
    Forall (fun x => f32_is_finite x = true) xs ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (S + atomic_f32_envelope (W - 1)%nat S) + eta_f32 < f32_max_R ->
    (* (a) Any concurrent arrival order [ys] accumulated onto zero-init buffer *)
    (forall ys, Permutation xs ys ->
       f32_is_finite (fold_f32_add f32_zero ys) = true /\
       Rabs (f32_to_R (fold_f32_add f32_zero ys) - sum_R xs) <=
         atomic_f32_envelope (W - 1)%nat S) /\
    (* (b) Any reduction tree [t] over any permutation of the [W] ranks *)
    (forall t, Permutation xs (tree_leaves t) ->
       f32_is_finite (tree_eval t) = true /\
       Rabs (f32_to_R (tree_eval t) - sum_R xs) <=
         atomic_f32_envelope (W - 1)%nat S).
Proof.
  intros xs W S HW Hfin Hwu Hnoov.
  split.
  - intros ys Hperm.
    assert (Hlen_ys : length ys = W) by (unfold W; symmetry; apply Permutation_length; exact Hperm).
    destruct ys as [|y0 yrest]; [cbn in Hlen_ys; lia|].
    assert (Hfin_ys : Forall (fun y => f32_is_finite y = true) (y0 :: yrest))
      by (eapply Permutation_Forall; eassumption).
    inversion Hfin_ys as [|? ? Hy0 Hyrest]; subst.
    cbn [fold_f32_add fold_left].
    destruct (f32_add_zero_l y0 Hy0) as [Hacc_fin Hacc_R].
    assert (Hlen_rest : length yrest = (W - 1)%nat) by (cbn in Hlen_ys; lia).
    assert (HS_eq : Rabs (f32_to_R (f32_add f32_zero y0)) + sum_R_abs yrest = S).
    { rewrite Hacc_R. unfold S. rewrite (sum_R_abs_perm xs (y0 :: yrest) Hperm). reflexivity. }
    pose proof (atomic_add_f32_order_independent_bound (f32_add f32_zero y0) yrest yrest
                  (Permutation_refl yrest) Hacc_fin Hyrest) as Hbound.
    rewrite Hlen_rest, HS_eq in Hbound.
    destruct (Hbound Hwu Hnoov) as [Hf_end Herr_end].
    split; [exact Hf_end|].
    rewrite (sum_R_perm xs (y0 :: yrest) Hperm).
    cbn [sum_R]. rewrite <- Hacc_R. exact Herr_end.
  - intros t Hperm.
    assert (Hlen_t : length (tree_leaves t) = W)
      by (unfold W; symmetry; apply Permutation_length; exact Hperm).
    assert (Hd_le : (tree_depth t <= W - 1)%nat).
    { pose proof (tree_depth_le_internal_nodes t).
      rewrite tree_internal_nodes_eq, Hlen_t in H. exact H. }
    rewrite <- tree_f32_envelope_diag.
    apply (f32_red_tree_depth_envelope xs t (W - 1)%nat Hperm Hfin Hd_le Hwu).
    rewrite tree_f32_envelope_diag. exact Hnoov.
Qed.

Theorem multigpu_atomic_f32_two_schedules_diff :
  forall (xs ys1 ys2 : list f32),
    let W := length xs in
    let S := sum_R_abs xs in
    (1 <= W)%nat ->
    Permutation xs ys1 ->
    Permutation xs ys2 ->
    Forall (fun x => f32_is_finite x = true) xs ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (S + atomic_f32_envelope (W - 1)%nat S) + eta_f32 < f32_max_R ->
    Rabs (f32_to_R (fold_f32_add f32_zero ys1) - f32_to_R (fold_f32_add f32_zero ys2)) <=
      2 * atomic_f32_envelope (W - 1)%nat S.
Proof.
  intros xs ys1 ys2 W S HW Hp1 Hp2 Hfin Hwu Hnoov.
  destruct (multigpu_atomic_f32_allreduce_envelope xs HW Hfin Hwu Hnoov) as [Hseq _].
  destruct (Hseq ys1 Hp1) as [_ H1].
  destruct (Hseq ys2 Hp2) as [_ H2].
  replace (f32_to_R (fold_f32_add f32_zero ys1) - f32_to_R (fold_f32_add f32_zero ys2))
    with ((f32_to_R (fold_f32_add f32_zero ys1) - sum_R xs) +
          -(f32_to_R (fold_f32_add f32_zero ys2) - sum_R xs)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_Ropp. unfold W, S in *. lra.
Qed.

(** ** 4. Canonical Balanced Binary-Tree ([Nat.log2_up W]) & Linear Ring Envelopes *)

Fixpoint pair_up (ts : list f32_red_tree) : list f32_red_tree :=
  match ts with
  | [] => []
  | [t] => [t]
  | t1 :: t2 :: rest => TNode t1 t2 :: pair_up rest
  end.

Lemma pair_up_nonempty : forall ts,
  (1 <= length ts)%nat -> (1 <= length (pair_up ts))%nat.
Proof.
  intros [|t1 [|t2 rest]] H; cbn in *; lia.
Qed.

Lemma pair_up_length_le : forall ts m,
  (length ts <= 2 * m)%nat -> (length (pair_up ts) <= m)%nat.
Proof.
  intro ts.
  induction ts as [ts IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length f32_red_tree))).
  destruct ts as [|t1 [|t2 rest']].
  - intros m H. cbn in *; lia.
  - intros m H. cbn in *; lia.
  - intros [|m'] H; [cbn in H; lia|].
    cbn [pair_up length].
    assert (Hlt : (length rest' < length (t1 :: t2 :: rest'))%nat) by (cbn; lia).
    specialize (IH rest' Hlt m' ltac:(cbn in H; lia)).
    lia.
Qed.

Lemma pair_up_length_pow2 : forall ts m,
  length ts = (2 * m)%nat -> length (pair_up ts) = m.
Proof.
  intro ts.
  induction ts as [ts IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length f32_red_tree))).
  destruct ts as [|t1 [|t2 rest']].
  - intros m H. cbn in *; lia.
  - intros m H. cbn in *; lia.
  - intros [|m'] H; [cbn in H; lia|].
    cbn [pair_up length].
    assert (Hlt : (length rest' < length (t1 :: t2 :: rest'))%nat) by (cbn; lia).
    specialize (IH rest' Hlt m' ltac:(cbn in H; lia)).
    lia.
Qed.

Lemma pair_up_leaves : forall ts,
  concat (map tree_leaves (pair_up ts)) = concat (map tree_leaves ts).
Proof.
  intro ts.
  induction ts as [ts IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length f32_red_tree))).
  destruct ts as [|t1 [|t2 rest']]; [reflexivity | reflexivity |].
  cbn [pair_up map concat tree_leaves].
  assert (Hlt : (length rest' < length (t1 :: t2 :: rest'))%nat) by (cbn; lia).
  rewrite (IH rest' Hlt).
  rewrite app_assoc. reflexivity.
Qed.

Lemma pair_up_depth : forall ts d,
  Forall (fun t => (tree_depth t <= d)%nat) ts ->
  Forall (fun t => (tree_depth t <= S d)%nat) (pair_up ts).
Proof.
  intro ts.
  induction ts as [ts IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length f32_red_tree))).
  intros d Hall.
  destruct ts as [|t1 [|t2 rest']].
  - constructor.
  - cbn [pair_up]. inversion Hall as [|? ? H1 _]; subst.
    constructor; [lia | constructor].
  - cbn [pair_up].
    inversion Hall as [|? ? H1 Hall1]; subst.
    inversion Hall1 as [|? ? H2 Hall2]; subst.
    constructor; [cbn; lia|].
    assert (Hlt : (length rest' < length (t1 :: t2 :: rest'))%nat) by (cbn; lia).
    exact (IH rest' Hlt d Hall2).
Qed.

Lemma pair_up_exact_depth : forall ts d,
  Nat.Even (length ts) ->
  Forall (fun t => tree_depth t = d) ts ->
  Forall (fun t => tree_depth t = S d) (pair_up ts).
Proof.
  intro ts.
  induction ts as [ts IH] using (well_founded_induction (Wf_nat.well_founded_ltof _ (@length f32_red_tree))).
  intros d [k Hlen] Hall.
  destruct ts as [|t1 [|t2 rest']].
  - constructor.
  - cbn in Hlen. lia.
  - cbn [pair_up].
    inversion Hall as [|? ? H1 Hall1]; subst.
    inversion Hall1 as [|? ? H2 Hall2]; subst.
    constructor; [cbn; lia|].
    assert (Hlt : (length rest' < length (t1 :: t2 :: rest'))%nat) by (cbn; lia).
    apply (IH rest' Hlt (tree_depth t1)); [|exact Hall2].
    exists (k - 1)%nat. cbn in Hlen. lia.
Qed.

Lemma iter_pair_up_props : forall k ts d,
  (1 <= length ts <= Nat.pow 2 k)%nat ->
  Forall (fun t => (tree_depth t <= d)%nat) ts ->
  exists t,
    Nat.iter k pair_up ts = [t] /\
    tree_leaves t = concat (map tree_leaves ts) /\
    (tree_depth t <= d + k)%nat.
Proof.
  induction k as [|k IH]; intros ts d [Hge Hle] Hdep.
  - cbn [Nat.pow] in Hle.
    destruct ts as [|t [|t2 rest]]; cbn in *; try lia.
    exists t. rewrite app_nil_r.
    inversion Hdep as [|? ? Ht _]; subst.
    repeat split; lia.
  - assert (Hcomm : Nat.iter (S k) pair_up ts = Nat.iter k pair_up (pair_up ts)).
    { clear - k ts. induction k as [|k IHk]; [reflexivity|].
      change (pair_up (Nat.iter (S k) pair_up ts) = pair_up (Nat.iter k pair_up (pair_up ts))).
      f_equal. exact IHk. }
    rewrite Hcomm.
    assert (Hlen1 : (1 <= length (pair_up ts))%nat) by (apply pair_up_nonempty; exact Hge).
    assert (Hlen2 : (length (pair_up ts) <= Nat.pow 2 k)%nat).
    { apply pair_up_length_le. cbn [Nat.pow] in Hle. lia. }
    assert (Hdep1 : Forall (fun t => (tree_depth t <= S d)%nat) (pair_up ts))
      by (apply pair_up_depth; exact Hdep).
    destruct (IH (pair_up ts) (S d) (conj Hlen1 Hlen2) Hdep1) as [t [Heq [Hlvs Hdt]]].
    exists t. rewrite pair_up_leaves in Hlvs.
    repeat split; [exact Heq | exact Hlvs | lia].
Qed.

Lemma concat_map_tree_leaves_TLeaf : forall xs,
  concat (map tree_leaves (map TLeaf xs)) = xs.
Proof.
  induction xs as [|x rest IH]; cbn; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Definition build_balanced_tree (xs : list f32) : f32_red_tree :=
  match Nat.iter (Nat.log2_up (length xs)) pair_up (map TLeaf xs) with
  | t :: _ => t
  | [] => TLeaf f32_zero
  end.

Lemma build_balanced_tree_spec : forall xs,
  (1 <= length xs)%nat ->
  tree_leaves (build_balanced_tree xs) = xs /\
  (tree_depth (build_balanced_tree xs) <= Nat.log2_up (length xs))%nat.
Proof.
  intros xs Hlen.
  unfold build_balanced_tree.
  assert (Hpow : (length xs <= Nat.pow 2 (Nat.log2_up (length xs)))%nat).
  { destruct (Nat.eq_dec (length xs) 1%nat) as [Heq|Hneq].
    - rewrite Heq. cbn. lia.
    - pose proof (Nat.log2_up_spec (length xs) ltac:(lia)) as [_ Hup]. exact Hup. }
  assert (Hmap_len : (1 <= length (map TLeaf xs) <= Nat.pow 2 (Nat.log2_up (length xs)))%nat)
    by (rewrite length_map; lia).
  assert (Hdep0 : Forall (fun t => (tree_depth t <= 0)%nat) (map TLeaf xs)).
  { rewrite Forall_map. apply Forall_forall. intros; cbn; lia. }
  destruct (iter_pair_up_props (Nat.log2_up (length xs)) (map TLeaf xs) 0%nat Hmap_len Hdep0)
    as [t [Heq [Hlvs Hdt]]].
  rewrite Heq. rewrite concat_map_tree_leaves_TLeaf in Hlvs.
  split; [exact Hlvs | lia].
Qed.

(** Canonical balanced binary-tree FP32 AllReduce envelope for ANY [W >= 1] ranks,
    achieving the tighter logarithmic depth bound [gamma_f32 (Nat.log2_up W)]. *)
Theorem balanced_tree_f32_allreduce_envelope :
  forall (xs : list f32),
    let W := length xs in
    let d := Nat.log2_up W in
    let S := sum_R_abs xs in
    (1 <= W)%nat ->
    Forall (fun x => f32_is_finite x = true) xs ->
    INR d * u_f32 < 1 ->
    (1 + u_f32) * (S + tree_f32_envelope d (W - 1)%nat S) + eta_f32 < f32_max_R ->
    f32_is_finite (tree_eval (build_balanced_tree xs)) = true /\
    Rabs (f32_to_R (tree_eval (build_balanced_tree xs)) - sum_R xs) <=
      tree_f32_envelope d (W - 1)%nat S.
Proof.
  intros xs W d S HW Hfin Hdu Hnoov.
  destruct (build_balanced_tree_spec xs HW) as [Hlvs Hdep].
  apply (f32_red_tree_depth_envelope xs (build_balanced_tree xs) d);
    [rewrite Hlvs; apply Permutation_refl | exact Hfin | exact Hdep | exact Hdu | exact Hnoov].
Qed.

(** Specialized power-of-two ([W = 2^k]) balanced binary-tree AllReduce envelope:
    [gamma_f32 k * sum_R_abs xs + (INR (2^k - 1) / (1 - INR k * u_f32)) * eta_f32]. *)
Theorem pow2_tree_f32_allreduce_envelope :
  forall (k : nat) (xs : list f32),
    length xs = Nat.pow 2 k ->
    let S := sum_R_abs xs in
    Forall (fun x => f32_is_finite x = true) xs ->
    INR k * u_f32 < 1 ->
    (1 + u_f32) * (S + tree_f32_envelope k (Nat.pow 2 k - 1)%nat S) + eta_f32 < f32_max_R ->
    f32_is_finite (tree_eval (build_balanced_tree xs)) = true /\
    Rabs (f32_to_R (tree_eval (build_balanced_tree xs)) - sum_R xs) <=
      gamma_f32 k * S + (INR (Nat.pow 2 k - 1)%nat / (1 - INR k * u_f32)) * eta_f32.
Proof.
  intros k xs Hlen S Hfin Hku Hnoov.
  assert (Hlog : Nat.log2_up (length xs) = k).
  { rewrite Hlen. apply Nat.log2_up_pow2. lia. }
  assert (Hge1 : (1 <= length xs)%nat).
  { rewrite Hlen. pose proof (Nat.pow_nonzero 2 k ltac:(lia)). lia. }
  pose proof (balanced_tree_f32_allreduce_envelope xs Hge1 Hfin) as Hbal.
  rewrite Hlog, Hlen in Hbal.
  exact (Hbal Hku Hnoov).
Qed.

(** Canonical linear ring / two-shot FP32 AllReduce & ReduceScatter reduction:
    each rank [r] folds the cyclic rotation [ring_rotate r xs] left-to-right. *)
Definition ring_rotate {A : Type} (r : nat) (xs : list A) : list A :=
  skipn r xs ++ firstn r xs.

Lemma ring_rotate_perm : forall (A : Type) (r : nat) (xs : list A),
  Permutation xs (ring_rotate r xs).
Proof.
  intros A r xs. unfold ring_rotate.
  rewrite <- (firstn_skipn r xs) at 1.
  apply Permutation_app_comm.
Qed.

Definition linear_f32_reduce (xs : list f32) : f32 :=
  match xs with
  | [] => f32_zero
  | x0 :: rest => fold_f32_add x0 rest
  end.

Theorem linear_ring_f32_allreduce_envelope :
  forall (r : nat) (xs : list f32),
    let W := length xs in
    let S := sum_R_abs xs in
    (1 <= W)%nat ->
    Forall (fun x => f32_is_finite x = true) xs ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (S + atomic_f32_envelope (W - 1)%nat S) + eta_f32 < f32_max_R ->
    f32_is_finite (linear_f32_reduce (ring_rotate r xs)) = true /\
    Rabs (f32_to_R (linear_f32_reduce (ring_rotate r xs)) - sum_R xs) <=
      atomic_f32_envelope (W - 1)%nat S.
Proof.
  intros r xs W S HW Hfin Hwu Hnoov.
  pose proof (ring_rotate_perm f32 r xs) as Hperm.
  assert (Hlen : length (ring_rotate r xs) = W)
    by (unfold W; symmetry; apply Permutation_length; exact Hperm).
  destruct (ring_rotate r xs) as [|y0 yrest] eqn:Erot; [cbn in Hlen; lia|].
  assert (Hfin_rot : Forall (fun y => f32_is_finite y = true) (y0 :: yrest))
    by (eapply Permutation_Forall; [exact Hperm | exact Hfin]).
  inversion Hfin_rot as [|? ? Hy0 Hyrest]; subst.
  cbn [linear_f32_reduce].
  assert (Hlen_rest : length yrest = (W - 1)%nat) by (cbn in Hlen; lia).
  assert (HS_eq : Rabs (f32_to_R y0) + sum_R_abs yrest = S).
  { unfold S. rewrite (sum_R_abs_perm xs (y0 :: yrest) Hperm). reflexivity. }
  pose proof (atomic_add_f32_order_independent_bound y0 yrest yrest
                (Permutation_refl yrest) Hy0 Hyrest) as Hbound.
  rewrite Hlen_rest, HS_eq in Hbound.
  destruct (Hbound Hwu Hnoov) as [Hf Herr].
  split; [exact Hf|].
  rewrite (sum_R_perm xs (y0 :: yrest) Hperm).
  exact Herr.
Qed.

(** ** 5. End-to-End Tier 2 Compute + Tier 3 Collective Error Composition *)

Fixpoint sum_list_R (xs : list R) : R :=
  match xs with
  | [] => 0
  | x :: rest => x + sum_list_R rest
  end.

Fixpoint sum_list_R_abs (xs : list R) : R :=
  match xs with
  | [] => 0
  | x :: rest => Rabs x + sum_list_R_abs rest
  end.

Lemma sum_list_R_map_f32 : forall xs,
  sum_list_R (map f32_to_R xs) = sum_R xs.
Proof.
  induction xs as [|x rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma sum_list_R_abs_map_f32 : forall xs,
  sum_list_R_abs (map f32_to_R xs) = sum_R_abs xs.
Proof.
  induction xs as [|x rest IH]; cbn; [reflexivity | rewrite IH; reflexivity].
Qed.

Lemma forall2_sum_diff_bound : forall computed exact eps_local,
  Forall2 (fun c e => Rabs (c - e) <= eps_local) computed exact ->
  Rabs (sum_list_R computed - sum_list_R exact) <= INR (length exact) * eps_local.
Proof.
  intros computed exact eps_local H.
  induction H as [|c e cs es Hce Hrest IH]; cbn [sum_list_R length].
  - cbn [INR]. replace (0 - 0) with 0 by ring. rewrite Rabs_R0. lra.
  - rewrite S_INR.
    replace ((c + sum_list_R cs) - (e + sum_list_R es))
      with ((c - e) + (sum_list_R cs - sum_list_R es)) by ring.
    eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma forall2_sum_abs_bound : forall computed exact eps_local,
  Forall2 (fun c e => Rabs (c - e) <= eps_local) computed exact ->
  sum_list_R_abs computed <= sum_list_R_abs exact + INR (length exact) * eps_local.
Proof.
  intros computed exact eps_local H.
  induction H as [|c e cs es Hce Hrest IH]; cbn [sum_list_R_abs length]; [cbn [INR]; lra|].
  rewrite S_INR.
  assert (Hc : Rabs c <= Rabs e + Rabs (c - e)).
  { replace c with (e + (c - e)) at 1 by ring. apply Rabs_triang. }
  lra.
Qed.

(** Pipeline error composition lemma bridging Tier 2 per-rank GEMM error
    [<= eps_local] on each of [W] ranks with a Tier 3 collective reduction
    having relative error [<= eps_coll] and additive underflow/FTZ allowance [delta]:
      [|reduced - sum exact| <= (1 + eps_coll) * (W * eps_local) + eps_coll * sum |exact| + delta]. *)
Theorem gemm_collective_error_compose :
  forall (exact computed : list R) (reduced eps_local eps_coll delta : R),
    0 <= eps_local ->
    0 <= eps_coll ->
    0 <= delta ->
    Forall2 (fun c e => Rabs (c - e) <= eps_local) computed exact ->
    Rabs (reduced - sum_list_R computed) <= eps_coll * sum_list_R_abs computed + delta ->
    let W := length exact in
    Rabs (reduced - sum_list_R exact) <=
      (1 + eps_coll) * (INR W * eps_local) + eps_coll * sum_list_R_abs exact + delta.
Proof.
  intros exact computed reduced eps_local eps_coll delta
         Heps_l Heps_c Hdelta Hlocal Hcoll W.
  pose proof (forall2_sum_diff_bound computed exact eps_local Hlocal) as Hdiff.
  pose proof (forall2_sum_abs_bound computed exact eps_local Hlocal) as Habs.
  fold W in Hdiff, Habs.
  replace (reduced - sum_list_R exact)
    with ((reduced - sum_list_R computed) + (sum_list_R computed - sum_list_R exact)) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  nra.
Qed.

(** Instantiated Tier 2 GEMM + Tier 3 concurrent [atom.add.sys.global.f32] AllReduce. *)
Theorem gemm_atomic_f32_allreduce_end_to_end :
  forall (exact : list R) (partials ys : list f32) (eps_local : R),
    let W := length exact in
    let S_comp := sum_R_abs partials in
    (1 <= W)%nat ->
    0 <= eps_local ->
    Forall (fun x => f32_is_finite x = true) partials ->
    Forall2 (fun c e => Rabs (f32_to_R c - e) <= eps_local) partials exact ->
    Permutation partials ys ->
    INR (W - 1)%nat * u_f32 < 1 ->
    (1 + u_f32) * (S_comp + atomic_f32_envelope (W - 1)%nat S_comp) + eta_f32 < f32_max_R ->
    f32_is_finite (fold_f32_add f32_zero ys) = true /\
    Rabs (f32_to_R (fold_f32_add f32_zero ys) - sum_list_R exact) <=
      (1 + gamma_f32 (W - 1)%nat) * (INR W * eps_local) +
      gamma_f32 (W - 1)%nat * sum_list_R_abs exact +
      (INR (W - 1)%nat / (1 - INR (W - 1)%nat * u_f32)) * eta_f32.
Proof.
  intros exact partials ys eps_local W S_comp HW Heps_l Hfin Hloc Hperm Hwu Hnoov.
  assert (Hlen : length partials = W) by (unfold W; eapply Forall2_length; exact Hloc).
  pose proof (multigpu_atomic_f32_allreduce_envelope partials) as Hall.
  rewrite Hlen in Hall.
  destruct (Hall HW Hfin Hwu Hnoov) as [Hseq _].
  destruct (Hseq ys Hperm) as [Hf_end Herr_end].
  split; [exact Hf_end|].
  apply gemm_collective_error_compose with (computed := map f32_to_R partials);
    [exact Heps_l
    |apply gamma_f32_nonneg; exact Hwu
    |unfold Rdiv; apply Rmult_le_pos;
       [apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]
       |apply Rlt_le, eta_f32_pos]
    |clear - Hloc; induction Hloc; constructor; [assumption | exact IHHloc]
    |rewrite sum_list_R_map_f32, sum_list_R_abs_map_f32; exact Herr_end].
Qed.

(** Instantiated Tier 2 GEMM + Tier 3 balanced binary-tree FP32 AllReduce. *)
Theorem gemm_tree_f32_allreduce_end_to_end :
  forall (exact : list R) (partials : list f32) (eps_local : R),
    let W := length exact in
    let d := Nat.log2_up W in
    let S_comp := sum_R_abs partials in
    (1 <= W)%nat ->
    0 <= eps_local ->
    Forall (fun x => f32_is_finite x = true) partials ->
    Forall2 (fun c e => Rabs (f32_to_R c - e) <= eps_local) partials exact ->
    INR d * u_f32 < 1 ->
    (1 + u_f32) * (S_comp + tree_f32_envelope d (W - 1)%nat S_comp) + eta_f32 < f32_max_R ->
    f32_is_finite (tree_eval (build_balanced_tree partials)) = true /\
    Rabs (f32_to_R (tree_eval (build_balanced_tree partials)) - sum_list_R exact) <=
      (1 + gamma_f32 d) * (INR W * eps_local) +
      gamma_f32 d * sum_list_R_abs exact +
      (INR (W - 1)%nat / (1 - INR d * u_f32)) * eta_f32.
Proof.
  intros exact partials eps_local W d S_comp HW Heps_l Hfin Hloc Hdu Hnoov.
  assert (Hlen : length partials = W) by (unfold W; eapply Forall2_length; exact Hloc).
  pose proof (balanced_tree_f32_allreduce_envelope partials) as Hbal.
  rewrite Hlen in Hbal.
  destruct (Hbal HW Hfin Hdu Hnoov) as [Hf_end Herr_end].
  split; [exact Hf_end|].
  apply gemm_collective_error_compose with (computed := map f32_to_R partials);
    [exact Heps_l
    |apply gamma_f32_nonneg; exact Hdu
    |unfold Rdiv; apply Rmult_le_pos;
       [apply Rmult_le_pos; [apply pos_INR | left; apply Rinv_0_lt_compat; lra]
       |apply Rlt_le, eta_f32_pos]
    |clear - Hloc; induction Hloc; constructor; [assumption | exact IHHloc]
    |rewrite sum_list_R_map_f32, sum_list_R_abs_map_f32; exact Herr_end].
Qed.
