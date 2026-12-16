(** * Order-independent IEEE 754 binary32 [atomicAdd] / [red.add.f32] error envelope
    Proves via Flocq that for any arrival permutation [ys] of finite binary32
    summands [xs] accumulated onto a finite initial value [init] using IEEE 754
    binary32 round-to-nearest-even addition ([f32_add]), under Higham's
    non-overflow and step-count bounds, the result is finite and lies within
    [atomic_f32_envelope (length xs) S] of the exact mathematical real sum,
    completely independent of concurrent thread/CTA arrival order.

    Separated from [Kcert.Spec.machine.AtomicReduction] so integer reduction
    and phase-separation theorems remain 100% zero-axiom while every Flocq
    declaration here is audited under [ci/floating_foundation_policy.json]. *)

From Stdlib Require Import Lists.List Sorting.Permutation ZArith.ZArith
  Arith.PeanoNat Bool.Bool Lia Reals.Reals Lra.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import Binary BinarySingleNaN.
From Flocq.Prop Require Import Relative.
Import ListNotations.
Open Scope R_scope.

Definition f32 : Type := Binary.binary_float 24 128.

Lemma f32_prec_gt_0 : Prec_gt_0 24.
Proof. unfold Prec_gt_0. lia. Qed.

Lemma f32_prec_lt_emax : BinarySingleNaN.Prec_lt_emax 24 128.
Proof. unfold BinarySingleNaN.Prec_lt_emax. lia. Qed.

Definition f32_qnan : {x : f32 | Binary.is_nan 24 128 x = true} :=
  exist _ (@Binary.B754_nan 24 128 false 4194304 eq_refl) eq_refl.

(** IEEE 754 binary32 round-to-nearest-even addition matching GPU
    [atom.global.add.f32] / [red.add.f32] on finite non-overflowing operands. *)
Definition f32_add (x y : f32) : f32 :=
  Binary.Bplus 24 128 f32_prec_gt_0 f32_prec_lt_emax
    (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE x y.

Definition f32_to_R (x : f32) : R := Binary.B2R 24 128 x.
Definition f32_is_finite (x : f32) : bool := Binary.is_finite 24 128 x.

Definition fold_f32_add (init : f32) (xs : list f32) : f32 :=
  fold_left f32_add xs init.

Fixpoint sum_R (xs : list f32) : R :=
  match xs with
  | [] => 0
  | x :: rest => f32_to_R x + sum_R rest
  end.

Fixpoint sum_R_abs (xs : list f32) : R :=
  match xs with
  | [] => 0
  | x :: rest => Rabs (f32_to_R x) + sum_R_abs rest
  end.

(** Binary32 RNE unit roundoff [u = 2^-24], half-subnormal floor [eta = 2^-150],
    and overflow threshold [2^128]. *)
Definition u_f32 : R := bpow radix2 (-24).
Definition eta_f32 : R := bpow radix2 (-150).
Definition f32_max_R : R := bpow radix2 128.

(** Higham's order-independent error envelope for [n] binary32 additions with
    total absolute mass [S = |init| + sum |x_i|]:
    [gamma_n * S + (n / (1 - n * u)) * eta]. *)
Definition gamma_f32 (n : nat) : R :=
  (INR n * u_f32) / (1 - INR n * u_f32).

Definition atomic_f32_envelope (n : nat) (S : R) : R :=
  gamma_f32 n * S + (INR n / (1 - INR n * u_f32)) * eta_f32.

(** Exact recurrence matching [k] steps of rounded addition with partial sum
    bound [S]. *)
Fixpoint atomic_f32_recurrence (k : nat) (S : R) : R :=
  match k with
  | O => 0
  | S k' =>
      let e := atomic_f32_recurrence k' S in
      e + u_f32 * (S + e) + eta_f32
  end.

Lemma u_f32_pos : 0 < u_f32.
Proof. unfold u_f32. apply bpow_gt_0. Qed.

Lemma eta_f32_pos : 0 < eta_f32.
Proof. unfold eta_f32. apply bpow_gt_0. Qed.

Lemma sum_R_perm : forall xs ys, Permutation xs ys -> sum_R xs = sum_R ys.
Proof.
  intros xs ys Hperm. induction Hperm; cbn; lra.
Qed.

Lemma sum_R_abs_perm : forall xs ys, Permutation xs ys -> sum_R_abs xs = sum_R_abs ys.
Proof.
  intros xs ys Hperm. induction Hperm; cbn; lra.
Qed.

Lemma sum_R_abs_nonneg : forall xs, 0 <= sum_R_abs xs.
Proof.
  induction xs as [|x rest IH]; cbn; [lra|].
  pose proof (Rabs_pos (f32_to_R x)). lra.
Qed.

Lemma sum_R_le_sum_R_abs : forall xs, Rabs (sum_R xs) <= sum_R_abs xs.
Proof.
  induction xs as [|x rest IH]; cbn.
  - rewrite Rabs_R0. lra.
  - eapply Rle_trans; [apply Rabs_triang | lra].
Qed.

Lemma atomic_f32_recurrence_nonneg : forall k S,
  0 <= S -> 0 <= atomic_f32_recurrence k S.
Proof.
  intros k S HS. induction k as [|k IH]; cbn; [lra|].
  pose proof u_f32_pos. pose proof eta_f32_pos.
  assert (0 <= u_f32 * (S + atomic_f32_recurrence k S)) by nra.
  lra.
Qed.

Lemma atomic_f32_recurrence_mono : forall k1 k2 S,
  (k1 <= k2)%nat -> 0 <= S ->
  atomic_f32_recurrence k1 S <= atomic_f32_recurrence k2 S.
Proof.
  intros k1 k2 S Hle HS.
  induction Hle as [|m Hle IH].
  - lra.
  - cbn. pose proof (atomic_f32_recurrence_nonneg m S HS).
    pose proof u_f32_pos. pose proof eta_f32_pos.
    assert (0 <= u_f32 * (S + atomic_f32_recurrence m S)) by nra.
    lra.
Qed.

(** Exact closed form: [atomic_f32_recurrence k S = ((1 + u)^k - 1) * (S + eta / u)]. *)
Lemma atomic_f32_recurrence_closed : forall k S,
  atomic_f32_recurrence k S = ((1 + u_f32) ^ k - 1) * (S + eta_f32 / u_f32).
Proof.
  intros k S.
  pose proof u_f32_pos as Hu.
  induction k as [|k IH]; cbn [atomic_f32_recurrence pow]; [ring|].
  rewrite IH. field. lra.
Qed.

(** Higham's Lemma 3.1: for [u >= 0],
    [(1 - n * u) * (1 + u)^n <= 1]. *)
Lemma higham_pow_bound : forall n u,
  0 <= u ->
  (1 - INR n * u) * (1 + u) ^ n <= 1.
Proof.
  intros n u Hu.
  induction n as [|n IH].
  - cbn. lra.
  - rewrite S_INR. simpl pow.
    pose proof (pos_INR n).
    assert (Hpow : 0 <= (1 + u) ^ n) by (apply pow_le; lra).
    assert (Hstep : (1 - (INR n + 1) * u) * (1 + u) <= 1 - INR n * u) by nra.
    replace ((1 - (INR n + 1) * u) * ((1 + u) * (1 + u) ^ n))
      with (((1 - (INR n + 1) * u) * (1 + u)) * (1 + u) ^ n) by ring.
    eapply Rle_trans; [| exact IH].
    apply Rmult_le_compat_r; assumption.
Qed.

Lemma atomic_f32_recurrence_le_envelope : forall n S,
  0 <= S ->
  INR n * u_f32 < 1 ->
  atomic_f32_recurrence n S <= atomic_f32_envelope n S.
Proof.
  intros n S HS Hnu.
  rewrite atomic_f32_recurrence_closed.
  pose proof u_f32_pos as Hu.
  pose proof eta_f32_pos as Heta.
  pose proof (higham_pow_bound n u_f32 (Rlt_le _ _ Hu)) as Hpow.
  assert (Hden : 0 < 1 - INR n * u_f32) by lra.
  assert (Hgamma : (1 + u_f32) ^ n - 1 <= gamma_f32 n).
  { unfold gamma_f32.
    apply Rmult_le_reg_r with (r := 1 - INR n * u_f32); [exact Hden|].
    unfold Rdiv. rewrite Rmult_assoc, Rinv_l by lra.
    nra. }
  assert (Hmass : 0 <= S + eta_f32 / u_f32).
  { assert (0 < eta_f32 / u_f32) by (apply Rdiv_lt_0_compat; assumption). lra. }
  unfold atomic_f32_envelope.
  replace (gamma_f32 n * S + INR n / (1 - INR n * u_f32) * eta_f32)
    with (gamma_f32 n * (S + eta_f32 / u_f32)).
  - apply Rmult_le_compat_r; assumption.
  - unfold gamma_f32. field. split; lra.
Qed.

(** Single-step IEEE 754 binary32 RNE rounding error bound from Flocq's
    [Relative.error_N_FLT]. *)
Lemma f32_round_error : forall x : R,
  Rabs (round radix2 (SpecFloat.fexp 24 128)
          (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) x - x)
  <= u_f32 * Rabs x + eta_f32.
Proof.
  intro x.
  change (SpecFloat.fexp 24 128) with (FLT_exp (-149) 24).
  change (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
    with (Znearest (fun z => negb (Z.even z))).
  destruct (error_N_FLT radix2 (-149) 24 ltac:(lia)
              (fun z => negb (Z.even z)) x)
    as [eps [eta [Heps [Heta [_ Hrnd]]]]].
  rewrite Hrnd.
  replace (x * (1 + eps) + eta - x) with (x * eps + eta) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_mult.
  simpl Z.opp in Heps. simpl Z.add in Heps.
  assert (Hu_eq : / 2 * bpow radix2 (-23) = u_f32).
  { unfold u_f32.
    replace (-24)%Z with (-1 + -23)%Z by lia.
    rewrite bpow_plus. change (bpow radix2 (-1)) with (/ 2). ring. }
  assert (Heta_eq : / 2 * bpow radix2 (-149) = eta_f32).
  { unfold eta_f32.
    replace (-150)%Z with (-1 + -149)%Z by lia.
    rewrite bpow_plus. change (bpow radix2 (-1)) with (/ 2). ring. }
  rewrite Hu_eq in Heps.
  rewrite Heta_eq in Heta.
  assert (Hmul : Rabs x * Rabs eps <= u_f32 * Rabs x).
  { rewrite Rmult_comm. apply Rmult_le_compat_r; [apply Rabs_pos | exact Heps]. }
  lra.
Qed.

(** Inductive step over an arbitrary list [ys] given a shared partial-sum
    magnitude cap [Sabs] and non-overflow guard. *)
Lemma fold_f32_add_step_invariant : forall ys acc exact_acc Sabs k_done,
  0 <= Sabs ->
  f32_is_finite acc = true ->
  Forall (fun y => f32_is_finite y = true) ys ->
  Rabs exact_acc + sum_R_abs ys <= Sabs ->
  Rabs (f32_to_R acc - exact_acc) <= atomic_f32_recurrence k_done Sabs ->
  (1 + u_f32) * (Sabs + atomic_f32_recurrence (k_done + length ys) Sabs) + eta_f32 < f32_max_R ->
  f32_is_finite (fold_f32_add acc ys) = true /\
  Rabs (f32_to_R (fold_f32_add acc ys) - (exact_acc + sum_R ys)) <=
    atomic_f32_recurrence (k_done + length ys) Sabs.
Proof.
  induction ys as [|y rest IH]; intros acc exact_acc Sabs k_done HS Hfin Hys Hmass Herr Hnoov;
    cbn [fold_f32_add fold_left sum_R sum_R_abs length] in *.
  - rewrite Nat.add_0_r in *.
    replace (exact_acc + 0) with exact_acc by ring.
    split; assumption.
  - inversion Hys as [|? ? Hy Hrest]; subst.
    set (sum_exact := f32_to_R acc + f32_to_R y).
    set (rnd := round radix2 (SpecFloat.fexp 24 128)
                  (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE) sum_exact).
    assert (Habs_next_exact : Rabs (exact_acc + f32_to_R y) <= Sabs).
    { eapply Rle_trans; [apply Rabs_triang|].
      pose proof (sum_R_abs_nonneg rest). lra. }
    assert (Habs_sum : Rabs sum_exact <= Sabs + atomic_f32_recurrence k_done Sabs).
    { unfold sum_exact.
      replace (f32_to_R acc + f32_to_R y)
        with ((f32_to_R acc - exact_acc) + (exact_acc + f32_to_R y)) by ring.
      eapply Rle_trans; [apply Rabs_triang | lra]. }
    pose proof (f32_round_error sum_exact) as Hrnd_err.
    fold rnd in Hrnd_err.
    assert (Hrnd_abs : Rabs rnd < f32_max_R).
    { assert (Hrnd_le : Rabs rnd <= Rabs sum_exact + Rabs (rnd - sum_exact)).
      { replace rnd with (sum_exact + (rnd - sum_exact)) at 1 by ring.
        apply Rabs_triang. }
      pose proof u_f32_pos.
      assert (Hmono : atomic_f32_recurrence k_done Sabs <=
                      atomic_f32_recurrence (k_done + S (length rest)) Sabs).
      { apply atomic_f32_recurrence_mono; [lia | exact HS]. }
      nra. }
    pose proof (Binary.Bplus_correct 24 128 f32_prec_gt_0 f32_prec_lt_emax
                  (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE acc y Hfin Hy) as Hbp.
    fold f32_to_R in Hbp. fold sum_exact in Hbp. fold rnd in Hbp.
    fold f32_max_R in Hbp.
    rewrite Rlt_bool_true in Hbp by exact Hrnd_abs.
    destruct Hbp as [Hb2r [Hbfin _]].
    change (round radix2 (SpecFloat.fexp 24 128) (BinarySingleNaN.round_mode BinarySingleNaN.mode_NE)
              (Binary.B2R 24 128 acc + Binary.B2R 24 128 y)) with rnd in Hb2r.
    assert (Herr_next :
      Rabs (f32_to_R (f32_add acc y) - (exact_acc + f32_to_R y)) <=
      atomic_f32_recurrence (S k_done) Sabs).
    { change (f32_to_R (f32_add acc y)) with (Binary.B2R 24 128
        (Binary.Bplus 24 128 f32_prec_gt_0 f32_prec_lt_emax
          (fun _ _ => f32_qnan) BinarySingleNaN.mode_NE acc y)).
      rewrite Hb2r.
      replace (rnd - (exact_acc + f32_to_R y))
        with ((rnd - sum_exact) + (f32_to_R acc - exact_acc)) by (unfold sum_exact; ring).
      eapply Rle_trans; [apply Rabs_triang|].
      cbn [atomic_f32_recurrence]. cbv zeta.
      assert (Hmul_u : u_f32 * Rabs sum_exact <=
                       u_f32 * (Sabs + atomic_f32_recurrence k_done Sabs)).
      { apply Rmult_le_compat_l; [apply Rlt_le, u_f32_pos | exact Habs_sum]. }
      lra. }
    replace (k_done + S (length rest))%nat with (S k_done + length rest)%nat in Hnoov |- * by lia.
    replace (exact_acc + (f32_to_R y + sum_R rest))
      with ((exact_acc + f32_to_R y) + sum_R rest) by ring.
    apply (IH (f32_add acc y) (exact_acc + f32_to_R y) Sabs (S k_done)); try assumption.
    eapply Rle_trans; [| exact Hmass].
    pose proof (Rabs_triang exact_acc (f32_to_R y)). lra.
Qed.

(** Order-independent IEEE 754 binary32 [atomicAdd] / [red.add.f32] error
    envelope theorem:
    For ANY arrival permutation [ys] of finite summands [xs] with initial
    finite value [init], total absolute mass [S = |init| + sum |x_i|],
    [n * u_f32 < 1], and non-overflow margin [(1 + u_f32) * (S + envelope) + eta < 2^128]:
    1. Folding [f32_add] in arrival order [ys] produces a finite [f32] result.
    2. Its real value is within [atomic_f32_envelope (length xs) S] of the
       exact mathematical sum [f32_to_R init + sum_R xs], completely
       independent of the concurrent thread arrival order [ys]. *)
Theorem atomic_add_f32_order_independent_bound :
  forall (init : f32) (xs ys : list f32),
    Permutation xs ys ->
    f32_is_finite init = true ->
    Forall (fun x => f32_is_finite x = true) xs ->
    let n := length xs in
    let S := Rabs (f32_to_R init) + sum_R_abs xs in
    INR n * u_f32 < 1 ->
    (1 + u_f32) * (S + atomic_f32_envelope n S) + eta_f32 < f32_max_R ->
    f32_is_finite (fold_f32_add init ys) = true /\
    Rabs (f32_to_R (fold_f32_add init ys) - (f32_to_R init + sum_R xs)) <=
      atomic_f32_envelope n S.
Proof.
  intros init xs ys Hperm Hinit Hxs n S Hnu Hnoov.
  assert (Hlen : length ys = n) by (unfold n; symmetry; apply Permutation_length; exact Hperm).
  assert (Hys : Forall (fun y => f32_is_finite y = true) ys)
    by (eapply Permutation_Forall; eassumption).
  assert (HS_nonneg : 0 <= S).
  { unfold S. pose proof (Rabs_pos (f32_to_R init)). pose proof (sum_R_abs_nonneg xs). lra. }
  assert (Hrec_le : atomic_f32_recurrence n S <= atomic_f32_envelope n S)
    by (apply atomic_f32_recurrence_le_envelope; assumption).
  pose proof (fold_f32_add_step_invariant ys init (f32_to_R init) S O
                HS_nonneg Hinit Hys) as Hstep.
  cbn [Nat.add atomic_f32_recurrence] in Hstep.
  rewrite Hlen in Hstep.
  destruct Hstep as [Hfin Herr].
  - unfold S. rewrite (sum_R_abs_perm xs ys Hperm). lra.
  - replace (f32_to_R init - f32_to_R init) with 0 by ring.
    rewrite Rabs_R0. lra.
  - pose proof u_f32_pos. nra.
  - split; [exact Hfin|].
    rewrite (sum_R_perm xs ys Hperm).
    eapply Rle_trans; [exact Herr | exact Hrec_le].
Qed.

(** Corollary: any two arrival orders [ys1], [ys2] of the same concurrent
    FP32 atomic updates differ by at most [2 * atomic_f32_envelope n S]. *)
Theorem atomic_add_f32_two_orders_diff :
  forall (init : f32) (xs ys1 ys2 : list f32),
    Permutation xs ys1 ->
    Permutation xs ys2 ->
    f32_is_finite init = true ->
    Forall (fun x => f32_is_finite x = true) xs ->
    let n := length xs in
    let S := Rabs (f32_to_R init) + sum_R_abs xs in
    INR n * u_f32 < 1 ->
    (1 + u_f32) * (S + atomic_f32_envelope n S) + eta_f32 < f32_max_R ->
    Rabs (f32_to_R (fold_f32_add init ys1) - f32_to_R (fold_f32_add init ys2)) <=
      2 * atomic_f32_envelope n S.
Proof.
  intros init xs ys1 ys2 Hp1 Hp2 Hinit Hxs n S Hnu Hnoov.
  destruct (atomic_add_f32_order_independent_bound init xs ys1 Hp1 Hinit Hxs Hnu Hnoov)
    as [_ H1].
  destruct (atomic_add_f32_order_independent_bound init xs ys2 Hp2 Hinit Hxs Hnu Hnoov)
    as [_ H2].
  replace (f32_to_R (fold_f32_add init ys1) - f32_to_R (fold_f32_add init ys2))
    with ((f32_to_R (fold_f32_add init ys1) - (f32_to_R init + sum_R xs)) +
          -((f32_to_R (fold_f32_add init ys2) - (f32_to_R init + sum_R xs)))) by ring.
  eapply Rle_trans; [apply Rabs_triang|].
  rewrite Rabs_Ropp. unfold n, S in *. lra.
Qed.

(** Bounded-summand corollary: if every summand satisfies [|x_i| <= M],
    then [S <= |init| + n * M] gives an explicit closed-form envelope. *)
Lemma sum_R_abs_bounded : forall xs M,
  Forall (fun x => Rabs (f32_to_R x) <= M) xs ->
  sum_R_abs xs <= INR (length xs) * M.
Proof.
  induction xs as [|x rest IH]; intros M H; cbn [sum_R_abs length]; [cbn [INR]; lra|].
  inversion H as [|? ? Hx Hrest]; subst.
  specialize (IH M Hrest).
  rewrite S_INR. lra.
Qed.

Theorem atomic_add_f32_bounded_summands :
  forall (init : f32) (xs ys : list f32) (M : R),
    Permutation xs ys ->
    f32_is_finite init = true ->
    Forall (fun x => f32_is_finite x = true) xs ->
    Forall (fun x => Rabs (f32_to_R x) <= M) xs ->
    let n := length xs in
    let S_cap := Rabs (f32_to_R init) + INR n * M in
    INR n * u_f32 < 1 ->
    (1 + u_f32) * (S_cap + atomic_f32_envelope n S_cap) + eta_f32 < f32_max_R ->
    f32_is_finite (fold_f32_add init ys) = true /\
    Rabs (f32_to_R (fold_f32_add init ys) - (f32_to_R init + sum_R xs)) <=
      atomic_f32_envelope n S_cap.
Proof.
  intros init xs ys M Hperm Hinit Hxs Hbound n S_cap Hnu Hnoov.
  set (S := Rabs (f32_to_R init) + sum_R_abs xs).
  assert (HS_le : S <= S_cap).
  { unfold S, S_cap, n. pose proof (sum_R_abs_bounded xs M Hbound). lra. }
  assert (Hgam_nonneg : 0 <= gamma_f32 n).
  { unfold gamma_f32, Rdiv.
    assert (0 <= INR n * u_f32) by (apply Rmult_le_pos; [apply pos_INR | apply Rlt_le, u_f32_pos]).
    apply Rmult_le_pos; [lra | left; apply Rinv_0_lt_compat; lra]. }
  assert (Henv_le : atomic_f32_envelope n S <= atomic_f32_envelope n S_cap).
  { unfold atomic_f32_envelope. nra. }
  pose proof u_f32_pos.
  destruct (atomic_add_f32_order_independent_bound init xs ys Hperm Hinit Hxs Hnu) as [Hfin Herr].
  - change (length xs) with n. change (Rabs (f32_to_R init) + sum_R_abs xs) with S. nra.
  - split; [exact Hfin|].
    change (length xs) with n in Herr.
    change (Rabs (f32_to_R init) + sum_R_abs xs) with S in Herr.
    lra.
Qed.
