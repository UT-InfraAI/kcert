(** * FP8 quantization and widening (#1549).
    Narrowing any source format to [Float8E4M3FN] or [Float8E5M2] with
    round-to-nearest-even and saturation ("satfinite") always yields a finite
    FP8 value; for inputs within the FP8 range the error is at most half an
    ulp relative or half the subnormal step absolute; inputs beyond the range
    (and infinities) give the signed largest finite value. Widening every
    non-NaN FP8 encoding to [Binary32] is exact. The rounding step is proved
    through Flocq's [binary_round_correct]; the finite post-rounding packing
    is checked by evaluation over every value the rounding can produce. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Lia Reals.Reals Lra List Floats.SpecFloat.
From Flocq.Core Require Import Core.
From Flocq.IEEE754 Require Import BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingConversions.
From Kcert.Spec.numerics Require Import FloatingUnits.
Import ListNotations.
Open Scope Z_scope.

(** ** Rounding parameters of a descriptor and the post-rounding step *)
Definition fp8_prec d := floating_compute_precision_desc d.
Definition fp8_emax d := floating_compute_round_emax_desc d.
Definition fp8_shift d := SpecFloat.emin (fp8_prec d) (fp8_emax d) - floating_compute_emin_desc d.

(** The tail of [floating_compute_normalize_desc] after [binary_round]. *)
Definition fp8_post d mode rounded : spec_float :=
  let value := floating_compute_shift_exponent (- fp8_shift d) rounded in
  if FloatingCompute.floating_compute_round_guardb_desc d then
    match value with
    | S754_finite sign m e =>
        if floating_compute_finite_fields_validb_desc d (floating_compute_finite_fields_desc d sign m e)
        then value else FloatingCompute.floating_compute_round_overflow_desc d mode sign
    | S754_infinity sign => FloatingCompute.floating_compute_round_overflow_desc d mode sign
    | S754_nan | S754_zero _ => value
    end
  else value.

(** The saturating encoding of a rounded value. *)
Definition fp8_sat d rounded : Z :=
  let value := fp8_post d mode_NE rounded in
  match value with
  | S754_infinity sign => floating_compute_max_finite_desc d sign
  | _ => floating_compute_encode_desc d value
  end.

Lemma fp8_sat_value_round : forall d s m e,
  floating_compute_format_sat_value_desc d mode_NE true (S754_finite s m e) =
  fp8_sat d (binary_round (fp8_prec d) (fp8_emax d) mode_NE s m (e + fp8_shift d)).
Proof. intros d [|] m e; reflexivity. Qed.

(** ** Finite enumeration helpers *)
Definition sf_eqb (x y : spec_float) : bool :=
  match x, y with
  | S754_zero a, S754_zero b | S754_infinity a, S754_infinity b => Bool.eqb a b
  | S754_nan, S754_nan => true
  | S754_finite a m e, S754_finite b n f => Bool.eqb a b && Pos.eqb m n && Z.eqb e f
  | _, _ => false
  end.

Lemma sf_eqb_eq : forall x y, sf_eqb x y = true -> x = y.
Proof.
  intros [a|a| |a m e] [b|b| |b n f]; cbn; intro H; try discriminate;
    repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end;
    repeat match goal with
    | H : Bool.eqb _ _ = true |- _ => apply Bool.eqb_prop in H
    | H : Pos.eqb _ _ = true |- _ => apply Pos.eqb_eq in H
    | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
    end; subst; reflexivity.
Qed.

Definition zrange_forallb (f : Z -> bool) lo hi :=
  forallb (fun k => f (lo + Z.of_nat k)) (seq 0 (Z.to_nat (hi - lo + 1))).

Lemma zrange_forallb_spec : forall f lo hi, zrange_forallb f lo hi = true ->
  forall z, lo <= z <= hi -> f z = true.
Proof.
  intros f lo hi H z Hz. unfold zrange_forallb in H. rewrite forallb_forall in H.
  specialize (H (Z.to_nat (z - lo))). rewrite Z2Nat.id in H by lia.
  replace (lo + (z - lo)) with z in H by ring. apply H, in_seq. lia.
Qed.

Lemma bool_forallb_spec : forall (f : bool -> bool), forallb f [false; true] = true -> forall s, f s = true.
Proof. intros f H [|]; cbn in H; destruct (f true), (f false); easy. Qed.

Lemma zpower2_pow : forall k, 0 <= k -> Zpower radix2 k = 2 ^ k.
Proof. intros [|k|k] Hk; [reflexivity|reflexivity|lia]. Qed.

Lemma valid_binary_range : forall p emax s m e,
  valid_binary p emax (S754_finite s m e) = true ->
  Zpos m < 2 ^ p /\ SpecFloat.emin p emax <= e <= emax - p.
Proof.
  intros p emax s m e H. cbn [valid_binary] in H. unfold bounded, canonical_mantissa, SpecFloat.fexp in H.
  apply andb_prop in H as [H1 H2]. apply Z.eqb_eq in H1. apply Z.leb_le in H2.
  rewrite Zpos_digits2_pos in H1.
  pose proof (Zdigits_correct radix2 (Zpos m)) as [_ Hd].
  pose proof (Zdigits_ge_0 radix2 (Zpos m)) as Hd0.
  rewrite zpower2_pow in Hd by lia. cbn [Z.abs] in Hd.
  split; [|lia].
  eapply Z.lt_le_trans; [exact Hd|]. apply Z.pow_le_mono_r; lia.
Qed.

(** Integer comparison of two floats over a common lower exponent. *)
Lemma F2R_le_units : forall a ea b eb L, L <= ea -> L <= eb ->
  (a * 2 ^ (ea - L) <= b * 2 ^ (eb - L) <->
   (F2R (Float radix2 a ea) <= F2R (Float radix2 b eb))%R).
Proof.
  intros a ea b eb L Ha Hb.
  rewrite (F2R_change_exp radix2 L a ea Ha), (F2R_change_exp radix2 L b eb Hb).
  rewrite (zpower2_pow (ea - L)), (zpower2_pow (eb - L)) by lia. unfold F2R. cbn [Fnum Fexp].
  split; intro H.
  - apply Rmult_le_compat_r; [apply bpow_ge_0|]. now apply IZR_le.
  - apply le_IZR. apply Rmult_le_reg_r with (bpow radix2 L); [apply bpow_gt_0|exact H].
Qed.

Lemma F2R_shift : forall m e k,
  F2R (Float radix2 m (e + k)) = (F2R (Float radix2 m e) * bpow radix2 k)%R.
Proof. intros. unfold F2R. cbn [Fnum Fexp]. rewrite bpow_plus. ring. Qed.

Lemma Rabs_F2R_cond_Zopp : forall s m e,
  Rabs (F2R (Float radix2 (cond_Zopp s (Zpos m)) e)) = F2R (Float radix2 (Zpos m) e).
Proof. intros. rewrite <- F2R_Zabs, abs_cond_Zopp. reflexivity. Qed.

Lemma Rlt_bool_F2R_cond_Zopp : forall s m e,
  Rlt_bool (F2R (Float radix2 (cond_Zopp s (Zpos m)) e)) 0 = s.
Proof.
  intros [|] m e; [apply Rlt_bool_true; now apply F2R_lt_0
                  |apply Rlt_bool_false; now apply F2R_ge_0].
Qed.

Lemma bpow_double : forall k, bpow radix2 k = (2 * bpow radix2 (k - 1))%R.
Proof.
  intros k. change 2%R with (bpow radix2 1). rewrite <- bpow_plus. f_equal. ring.
Qed.

Lemma round_NE_FLT_error : forall emin p, Prec_gt_0 p -> forall x,
  (Rabs (round radix2 (FLT_exp emin p) ZnearestE x - x) <= bpow radix2 (- p) * Rabs x \/
   Rabs (round radix2 (FLT_exp emin p) ZnearestE x - x) <= bpow radix2 (emin - 1))%R.
Proof.
  intros emin p Hp x.
  pose proof (error_le_half_ulp radix2 (FLT_exp emin p) (fun t => negb (Z.even t)) x) as H.
  destruct (Rlt_le_dec (Rabs x) (bpow radix2 (emin + p))) as [Hs|Hb].
  - right. rewrite ulp_FLT_small in H by assumption.
    rewrite (bpow_double emin) in H.
    lra.
  - left. pose proof (ulp_FLT_le radix2 emin p x) as Hu.
    assert (bpow radix2 (emin + p - 1) <= Rabs x)%R.
    { eapply Rle_trans; [|exact Hb]. apply bpow_le. lia. }
    specialize (Hu H0).
    rewrite (bpow_double (1 - p)) in Hu. replace (1 - p - 1) with (- p) in Hu by ring.
    lra.
Qed.

(** ** The per-descriptor check *)
Definition fp8_maxval maxm maxe s := S754_finite s (Z.to_pos maxm) maxe.

Definition fp8_expected d maxm maxe s m e :=
  let eminf := SpecFloat.emin (fp8_prec d) (fp8_emax d) in
  if Zpos m * 2 ^ (e - eminf) <=? maxm * 2 ^ (maxe + fp8_shift d - eminf)
  then S754_finite s m (e - fp8_shift d) else fp8_maxval maxm maxe s.

Definition fp8_check_one d maxm maxe s mz e :=
  let m := Z.to_pos mz in
  negb (valid_binary (fp8_prec d) (fp8_emax d) (S754_finite s m e)) ||
  sf_eqb (floating_compute_decode_desc d (fp8_sat d (S754_finite s m e)))
    (fp8_expected d maxm maxe s m e).

Definition fp8_grid_ok d maxm maxe :=
  forallb (fun s => zrange_forallb (fun mz => zrange_forallb (fun e => fp8_check_one d maxm maxe s mz e)
      (SpecFloat.emin (fp8_prec d) (fp8_emax d)) (fp8_emax d - fp8_prec d))
    1 (2 ^ fp8_prec d - 1)) [false; true].

Definition sf_is_zero v := match v with S754_zero _ => true | _ => false end.

Definition fp8_specials_ok d maxm maxe :=
  forallb (fun s =>
    sf_eqb (floating_compute_decode_desc d (fp8_sat d (S754_infinity s))) (fp8_maxval maxm maxe s) &&
    sf_is_zero (floating_compute_decode_desc d (fp8_sat d (S754_zero s))) &&
    sf_eqb (floating_compute_decode_desc d
      (floating_compute_format_sat_value_desc d mode_NE true (S754_infinity s))) (fp8_maxval maxm maxe s) &&
    sf_is_zero (floating_compute_decode_desc d
      (floating_compute_format_sat_value_desc d mode_NE true (S754_zero s)))) [false; true].

Definition fp8_params_ok d maxm maxe :=
  let p := fp8_prec d in let emax := fp8_emax d in let shift := fp8_shift d in
  (0 <? p) && (p <? emax) && (0 <? maxm) && (maxm <? 2 ^ p) &&
  (floating_compute_emin_desc d <=? maxe) &&
  (SpecFloat.emin p emax <=? maxe + shift) && (maxe + shift + p <=? emax).

Definition fp8_check d maxm maxe :=
  fp8_params_ok d maxm maxe && fp8_specials_ok d maxm maxe && fp8_grid_ok d maxm maxe.

Lemma fp8_check_e4m3fn : fp8_check (floating_format_desc Float8E4M3FN) 14 5 = true.
Proof. vm_compute. reflexivity. Qed.

Lemma fp8_check_e5m2 : fp8_check (floating_format_desc Float8E5M2) 7 13 = true.
Proof. vm_compute. reflexivity. Qed.

(** ** Correctness of saturating rounding for a checked descriptor *)


Lemma fp8_params d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : fp8_params_ok d maxm maxe = true.
Proof. unfold fp8_check in Hcheck. now apply andb_prop in Hcheck as [[? ?]%andb_prop ?]. Qed.
Lemma fp8_specials d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : fp8_specials_ok d maxm maxe = true.
Proof. unfold fp8_check in Hcheck. now apply andb_prop in Hcheck as [[? ?]%andb_prop ?]. Qed.
Lemma fp8_grid d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : fp8_grid_ok d maxm maxe = true.
Proof. unfold fp8_check in Hcheck. now apply andb_prop in Hcheck as [? ?]. Qed.

Lemma fp8_param_facts d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : 0 < (fp8_prec d) /\ (fp8_prec d) < (fp8_emax d) /\ 0 < maxm < 2 ^ (fp8_prec d) /\ (floating_compute_emin_desc d) <= maxe /\
  (SpecFloat.emin (fp8_prec d) (fp8_emax d)) <= maxe + (fp8_shift d) /\ maxe + (fp8_shift d) + (fp8_prec d) <= (fp8_emax d).
Proof.
  pose proof (fp8_params d maxm maxe Hcheck) as H. unfold fp8_params_ok in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
  repeat match goal with
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  end. lia.
Qed.

Lemma fp8_prec_gt_0 d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : Prec_gt_0 (fp8_prec d).
Proof. unfold Prec_gt_0. pose proof (fp8_param_facts d maxm maxe Hcheck). lia. Qed.
Lemma fp8_prec_lt_emax d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : Prec_lt_emax (fp8_prec d) (fp8_emax d).
Proof. unfold Prec_lt_emax. pose proof (fp8_param_facts d maxm maxe Hcheck). lia. Qed.

Lemma fp8_maxval_real d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : forall s,
  specfloat_real (fp8_maxval maxm maxe s) = cond_Ropp s (F2R (Float radix2 maxm maxe)).
Proof.
  intros s. unfold fp8_maxval, specfloat_real. rewrite Z2Pos.id by (pose proof (fp8_param_facts d maxm maxe Hcheck); lia).
  apply F2R_cond_Zopp.
Qed.

Lemma fp8_specials_facts d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : forall s,
  floating_compute_decode_desc d (fp8_sat d (S754_infinity s)) = fp8_maxval maxm maxe s /\
  sf_is_zero (floating_compute_decode_desc d (fp8_sat d (S754_zero s))) = true /\
  floating_compute_decode_desc d (floating_compute_format_sat_value_desc d mode_NE true (S754_infinity s)) =
    fp8_maxval maxm maxe s /\
  sf_is_zero (floating_compute_decode_desc d
    (floating_compute_format_sat_value_desc d mode_NE true (S754_zero s))) = true.
Proof.
  intros s. pose proof (bool_forallb_spec _ (fp8_specials d maxm maxe Hcheck) s) as H. cbv beta in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H as [? ?] end.
  repeat split; try apply sf_eqb_eq; assumption.
Qed.

Lemma fp8_grid_fact d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : forall s m e,
  valid_binary (fp8_prec d) (fp8_emax d) (S754_finite s m e) = true ->
  floating_compute_decode_desc d (fp8_sat d (S754_finite s m e)) = fp8_expected d maxm maxe s m e.
Proof.
  intros s m e Hv. destruct (valid_binary_range _ _ _ _ _ Hv) as [Hm He].
  pose proof (bool_forallb_spec _ (fp8_grid d maxm maxe Hcheck) s) as H. cbv beta in H.
  pose proof (zrange_forallb_spec _ _ _ H (Zpos m) ltac:(lia)) as H1. cbv beta in H1.
  pose proof (zrange_forallb_spec _ _ _ H1 e He) as H2.
  unfold fp8_check_one in H2. cbn [Z.to_pos] in H2. rewrite Hv in H2.
  now apply sf_eqb_eq.
Qed.

Lemma sf_is_zero_real : forall v, sf_is_zero v = true -> specfloat_real v = 0%R /\ specfloat_finite v = true.
Proof. intros [| | |] H; try discriminate; split; reflexivity. Qed.

Lemma fp8_maxR_shift_eq d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : (F2R (Float radix2 maxm (maxe + fp8_shift d))) = ((F2R (Float radix2 maxm maxe)) * bpow radix2 (fp8_shift d))%R.
Proof. apply F2R_shift. Qed.

Lemma fp8_maxR_pos d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : (0 < (F2R (Float radix2 maxm maxe)))%R.
Proof. apply F2R_gt_0. cbn. pose proof (fp8_param_facts d maxm maxe Hcheck). lia. Qed.

Lemma fp8_maxR_shift_format d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : generic_format radix2 (FLT_exp (SpecFloat.emin (fp8_prec d) (fp8_emax d)) (fp8_prec d)) (F2R (Float radix2 maxm (maxe + fp8_shift d))).
Proof.
  apply generic_format_FLT. pose proof (fp8_param_facts d maxm maxe Hcheck) as F.
  apply (FLT_spec _ _ _ _ (Float radix2 maxm (maxe + (fp8_shift d)))); [reflexivity| |cbn; lia].
  cbn [Fnum]. rewrite zpower2_pow by lia. rewrite Z.abs_eq; lia.
Qed.

Lemma fp8_maxR_shift_lt d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : ((F2R (Float radix2 maxm (maxe + fp8_shift d))) < bpow radix2 (fp8_emax d))%R.
Proof.
  pose proof (fp8_param_facts d maxm maxe Hcheck) as F.
  apply Rlt_le_trans with (F2R (Float radix2 1 (fp8_emax d))).
  - rewrite (F2R_change_exp radix2 (maxe + (fp8_shift d)) 1 (fp8_emax d)) by lia.
    unfold F2R; cbn [Fnum Fexp]. apply Rmult_lt_compat_r; [apply bpow_gt_0|]. apply IZR_lt.
    rewrite zpower2_pow by lia.
    replace ((fp8_emax d) - (maxe + (fp8_shift d))) with ((fp8_prec d) + ((fp8_emax d) - (maxe + (fp8_shift d)) - (fp8_prec d))) by ring.
    rewrite Z.pow_add_r by lia.
    assert (0 < 2 ^ ((fp8_emax d) - (maxe + (fp8_shift d)) - (fp8_prec d))) by (apply Z.pow_pos_nonneg; lia). nia.
  - unfold F2R; cbn [Fnum Fexp]. lra.
Qed.

Lemma fp8_round_spec d maxm maxe (Hcheck : fp8_check d maxm maxe = true) : forall s m e,
  let x := F2R (Float radix2 (cond_Zopp s (Zpos m)) e) in
  let v := floating_compute_decode_desc d
    (floating_compute_format_sat_value_desc d mode_NE true (S754_finite s m e)) in
  specfloat_finite v = true /\
  ((Rabs x <= (F2R (Float radix2 maxm maxe)))%R -> (Rabs (specfloat_real v - x) <=
      Rmax (bpow radix2 (- (fp8_prec d)) * Rabs x) (bpow radix2 ((floating_compute_emin_desc d) - 1)))%R) /\
  (((F2R (Float radix2 maxm maxe)) < Rabs x)%R -> specfloat_real v = cond_Ropp s (F2R (Float radix2 maxm maxe))).
Proof.
  pose proof (fp8_prec_gt_0 d maxm maxe Hcheck) as HPrec.
  pose proof (fp8_prec_lt_emax d maxm maxe Hcheck) as HPrecE.
  intros s m e x v. unfold v. rewrite fp8_sat_value_round.
  set (x' := F2R (Float radix2 (cond_Zopp s (Zpos m)) (e + (fp8_shift d)))).
  assert (Hx' : x' = (x * bpow radix2 (fp8_shift d))%R) by apply F2R_shift.
  pose proof (binary_round_correct (fp8_prec d) (fp8_emax d) _ _ mode_NE s m (e + (fp8_shift d))) as [Hvalid Hcase].
  cbv zeta in Hcase. fold x' in Hcase.
  change (round_mode mode_NE) with ZnearestE in Hcase.
  change (SpecFloat.fexp (fp8_prec d) (fp8_emax d)) with (FLT_exp (SpecFloat.emin (fp8_prec d) (fp8_emax d)) (fp8_prec d)) in Hcase.
  set (r := binary_round (fp8_prec d) (fp8_emax d) mode_NE s m (e + (fp8_shift d))) in *.
  set (rx := round radix2 (FLT_exp (SpecFloat.emin (fp8_prec d) (fp8_emax d)) (fp8_prec d)) ZnearestE x') in *.
  pose proof (fp8_param_facts d maxm maxe Hcheck) as F.
  pose proof (fp8_maxR_pos d maxm maxe Hcheck) as Hmpos.
  pose proof (bpow_gt_0 radix2 (fp8_shift d)) as Hsh.
  assert (Hmpos' : (0 < (F2R (Float radix2 maxm (maxe + fp8_shift d))))%R) by (rewrite (fp8_maxR_shift_eq d maxm maxe Hcheck); apply Rmult_lt_0_compat; lra).
  assert (Hscale : forall a b, (a <= b <-> a * bpow radix2 (fp8_shift d) <= b * bpow radix2 (fp8_shift d))%R).
  { intros a b; split; intro H; [apply Rmult_le_compat_r; lra|apply Rmult_le_reg_r with (bpow radix2 (fp8_shift d)); lra]. }
  assert (Habsx' : Rabs x' = (Rabs x * bpow radix2 (fp8_shift d))%R).
  { rewrite Hx', Rabs_mult, (Rabs_pos_eq (bpow _ _)) by lra. reflexivity. }
  assert (Hle : (Rabs x <= (F2R (Float radix2 maxm maxe)))%R -> (Rabs rx <= (F2R (Float radix2 maxm (maxe + fp8_shift d))))%R).
  { intros H. apply Rabs_le. rewrite (fp8_maxR_shift_eq d maxm maxe Hcheck).
    assert (Hb : (Rabs x' <= (F2R (Float radix2 maxm (maxe + fp8_shift d))))%R) by (rewrite Habsx', (fp8_maxR_shift_eq d maxm maxe Hcheck); apply (proj1 (Hscale _ _)); exact H).
    rewrite (fp8_maxR_shift_eq d maxm maxe Hcheck) in Hb. apply Rabs_le_inv in Hb as [Hb1 Hb2]. split.
    - apply round_ge_generic; auto with typeclass_instances.
      rewrite <- (fp8_maxR_shift_eq d maxm maxe Hcheck). apply generic_format_opp, (fp8_maxR_shift_format d maxm maxe Hcheck).
    - apply round_le_generic; auto with typeclass_instances.
      rewrite <- (fp8_maxR_shift_eq d maxm maxe Hcheck). apply (fp8_maxR_shift_format d maxm maxe Hcheck). }
  assert (Hge : ((F2R (Float radix2 maxm maxe)) < Rabs x)%R -> ((F2R (Float radix2 maxm (maxe + fp8_shift d))) <= Rabs rx)%R).
  { intros H. assert (Hb : ((F2R (Float radix2 maxm (maxe + fp8_shift d))) <= Rabs x')%R).
    { rewrite Habsx', (fp8_maxR_shift_eq d maxm maxe Hcheck). apply (proj1 (Hscale _ _)). lra. }
    destruct (Rle_or_lt 0 x') as [Hp|Hn].
    - rewrite Rabs_pos_eq in Hb by lra.
      assert ((F2R (Float radix2 maxm (maxe + fp8_shift d))) <= rx)%R by (apply round_ge_generic; [auto with typeclass_instances|auto with typeclass_instances|apply (fp8_maxR_shift_format d maxm maxe Hcheck)|exact Hb]).
      rewrite Rabs_pos_eq; lra.
    - rewrite Rabs_left in Hb by lra.
      assert (rx <= - (F2R (Float radix2 maxm (maxe + fp8_shift d))))%R.
      { apply round_le_generic; auto with typeclass_instances; [|lra].
        apply generic_format_opp, (fp8_maxR_shift_format d maxm maxe Hcheck). }
      rewrite Rabs_left; lra. }
  assert (Herr : (Rabs (rx * bpow radix2 (- (fp8_shift d)) - x) <=
      Rmax (bpow radix2 (- (fp8_prec d)) * Rabs x) (bpow radix2 ((floating_compute_emin_desc d) - 1)))%R).
  { replace (rx * bpow radix2 (- (fp8_shift d)) - x)%R with ((rx - x') * bpow radix2 (- (fp8_shift d)))%R
      by (rewrite Hx', Rmult_minus_distr_r, Rmult_assoc, <- bpow_plus, Z.add_opp_diag_r; cbn; ring).
    rewrite Rabs_mult, (Rabs_pos_eq (bpow _ (- (fp8_shift d)))) by apply bpow_ge_0.
    destruct (round_NE_FLT_error (SpecFloat.emin (fp8_prec d) (fp8_emax d)) (fp8_prec d) _ x') as [H|H].
    - eapply Rle_trans; [|apply Rmax_l].
      replace (bpow radix2 (- (fp8_prec d)) * Rabs x)%R with (bpow radix2 (- (fp8_prec d)) * Rabs x' * bpow radix2 (- (fp8_shift d)))%R.
      + apply Rmult_le_compat_r; [apply bpow_ge_0|exact H].
      + rewrite Habsx', !Rmult_assoc, <- bpow_plus, Z.add_opp_diag_r. cbn. ring.
    - eapply Rle_trans; [|apply Rmax_r].
      replace (bpow radix2 ((floating_compute_emin_desc d) - 1)) with (bpow radix2 ((SpecFloat.emin (fp8_prec d) (fp8_emax d)) - 1) * bpow radix2 (- (fp8_shift d)))%R.
      + apply Rmult_le_compat_r; [apply bpow_ge_0|exact H].
      + rewrite <- bpow_plus. f_equal. unfold fp8_shift. ring. }
  destruct (Rlt_bool_spec (Rabs rx) (bpow radix2 (fp8_emax d))) as [Hlt|Hover].
  - destruct Hcase as [Hrx [Hfin Hsgn]].
    destruct r as [sz|sz| |sr mr er] eqn:Hr; try discriminate Hfin.
    + destruct ((fp8_specials_facts d maxm maxe Hcheck) sz) as [_ [Hz _]].
      destruct (sf_is_zero_real _ Hz) as [Hz0 Hzf].
      cbn in Hrx. rewrite Hz0, Hzf.
      split; [reflexivity|split].
      * intros _. rewrite <- Hrx in Herr. replace (0 * bpow radix2 (- (fp8_shift d)))%R with 0%R in Herr by ring. exact Herr.
      * intros H. specialize (Hge H). rewrite <- Hrx, Rabs_R0 in Hge.
        pose proof (F2R_gt_0 radix2 (Float radix2 maxm (maxe + (fp8_shift d))) ltac:(cbn; lia)). lra.
    + cbn in Hsgn. subst sr.
      rewrite ((fp8_grid_fact d maxm maxe Hcheck) s mr er Hvalid).
      destruct (valid_binary_range _ _ _ _ _ Hvalid) as [Hmr Her].
      assert (Hrabs : Rabs rx = F2R (Float radix2 (Zpos mr) er)).
      { rewrite <- Hrx. apply Rabs_F2R_cond_Zopp. }
      assert (Hexact : specfloat_real (S754_finite s mr (er - (fp8_shift d))) = (rx * bpow radix2 (- (fp8_shift d)))%R).
      { rewrite <- Hrx. cbn [specfloat_real SF2R]. rewrite <- F2R_shift. reflexivity. }
      unfold fp8_expected.
      destruct (Zpos mr * 2 ^ (er - (SpecFloat.emin (fp8_prec d) (fp8_emax d))) <=? maxm * 2 ^ (maxe + (fp8_shift d) - (SpecFloat.emin (fp8_prec d) (fp8_emax d)))) eqn:Ht.
      * apply Z.leb_le in Ht. apply (F2R_le_units _ _ _ _ (SpecFloat.emin (fp8_prec d) (fp8_emax d))) in Ht; [|lia|lia].
        split; [reflexivity|split].
        -- intros _. rewrite Hexact. exact Herr.
        -- intros H. specialize (Hge H). rewrite Hrabs in Hge.
           assert (Heq : F2R (Float radix2 (Zpos mr) er) = (F2R (Float radix2 maxm (maxe + fp8_shift d)))) by lra.
           cbn [specfloat_real]. rewrite F2R_cond_Zopp. f_equal.
           apply (Rmult_eq_reg_r (bpow radix2 (fp8_shift d))); [|lra].
           rewrite <- !F2R_shift. replace (er - (fp8_shift d) + (fp8_shift d)) with er by ring.
           exact Heq.
      * apply Z.leb_gt in Ht.
        assert (Hgt : ((F2R (Float radix2 maxm (maxe + fp8_shift d))) < Rabs rx)%R).
        { rewrite Hrabs. apply Rnot_le_lt. intro Hc.
          apply (F2R_le_units _ _ _ _ (SpecFloat.emin (fp8_prec d) (fp8_emax d))) in Hc; lia. }
        rewrite (fp8_maxval_real d maxm maxe Hcheck). split; [reflexivity|split].
        -- intros H. specialize (Hle H). lra.
        -- reflexivity.
  - rewrite Hcase. change (binary_overflow (fp8_prec d) (fp8_emax d) mode_NE s) with (S754_infinity s).
    destruct ((fp8_specials_facts d maxm maxe Hcheck) s) as [Hinf _]. rewrite Hinf, (fp8_maxval_real d maxm maxe Hcheck).
    split; [reflexivity|split].
    + intros H. specialize (Hle H). pose proof (fp8_maxR_shift_lt d maxm maxe Hcheck). lra.
    + reflexivity.
Qed.



(** ** Source-level saturating conversion *)
Lemma fp8_sat_value_valid : forall d mode saturate value,
  floating_raw_valid_desc d (floating_compute_format_sat_value_desc d mode saturate value).
Proof.
  intros d mode saturate value. unfold floating_compute_format_sat_value_desc.
  destruct saturate, (floating_compute_format_value_desc d mode value);
    apply floating_compute_encode_desc_valid || apply floating_compute_max_finite_desc_valid.
Qed.

Lemma fp8_satfinite_exists : forall source d raw,
  floating_raw_valid_desc source raw ->
  exists q, floating_compute_format_sat_desc source d NearestEven true raw = Some q /\
    floating_raw_valid_desc d q.
Proof.
  intros source d raw Hraw. unfold floating_compute_format_sat_desc.
  unfold floating_raw_valid_desc in Hraw.
  replace ((0 <=? raw) && (raw <? floating_capacity_desc source)) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  eexists. split; [reflexivity|apply fp8_sat_value_valid].
Qed.

Lemma fp8_source_spec : forall d maxm maxe, fp8_check d maxm maxe = true ->
  forall source raw q,
  floating_compute_format_sat_desc source d NearestEven true raw = Some q ->
  let v0 := floating_compute_decode_desc source raw in
  let v := floating_compute_decode_desc d q in
  let x := specfloat_real v0 in
  let maxR := F2R (Float radix2 maxm maxe) in
  (specfloat_finite v0 = true ->
    specfloat_finite v = true /\
    ((Rabs x <= maxR)%R -> (Rabs (specfloat_real v - x) <=
        Rmax (bpow radix2 (- fp8_prec d) * Rabs x) (bpow radix2 (floating_compute_emin_desc d - 1)))%R) /\
    ((maxR < Rabs x)%R -> specfloat_real v = if Rlt_bool x 0 then (- maxR)%R else maxR)) /\
  (forall sign, v0 = S754_infinity sign ->
    specfloat_finite v = true /\ specfloat_real v = if sign then (- maxR)%R else maxR).
Proof.
  intros d maxm maxe Hcheck source raw q Hq v0 v x maxR.
  unfold floating_compute_format_sat_desc in Hq.
  destruct (_ && _); [|discriminate].
  assert (Hq' : q = floating_compute_format_sat_value_desc d (floating_compute_mode NearestEven) true
    (floating_compute_decode_desc source raw)) by congruence.
  subst q. clear Hq.
  pose proof (fp8_maxR_pos d maxm maxe Hcheck) as Hpos. fold maxR in Hpos.
  unfold v, x, v0 in *. clear v x v0.
  change (floating_compute_mode NearestEven) with mode_NE.
  destruct (floating_compute_decode_desc source raw) as [sz|sz| |s m e].
  - destruct (fp8_specials_facts d maxm maxe Hcheck sz) as [_ [_ [_ Hz]]].
    destruct (sf_is_zero_real _ Hz) as [Hz0 Hzf]. rewrite Hz0, Hzf. cbn [specfloat_real].
    split; [intros _; split; [reflexivity|split]|intros ? H; discriminate H].
    + intros _. rewrite Rminus_0_r, Rabs_R0.
      eapply Rle_trans; [apply bpow_ge_0|apply Rmax_r].
    + rewrite Rabs_R0. intros H. lra.
  - split; [intros H; discriminate H|].
    intros sign Hs. injection Hs as <-.
    destruct (fp8_specials_facts d maxm maxe Hcheck sz) as [_ [_ [Hinf _]]].
    rewrite Hinf, (fp8_maxval_real d maxm maxe Hcheck). split; [reflexivity|].
    destruct sz; reflexivity.
  - split; intros; discriminate.
  - destruct (fp8_round_spec d maxm maxe Hcheck s m e) as [Hf [Herr Hsat]].
    split; [|intros ? H; discriminate H].
    intros _. cbn [specfloat_real]. rewrite Rlt_bool_F2R_cond_Zopp.
    split; [exact Hf|split; [exact Herr|]].
    intros H. rewrite (Hsat H). destruct s; reflexivity.
Qed.

(** ** Format constants *)
Lemma e4m3fn_prec : fp8_prec (floating_format_desc Float8E4M3FN) = 4.
Proof. reflexivity. Qed.
Lemma e4m3fn_unit : floating_compute_emin_desc (floating_format_desc Float8E4M3FN) - 1 = -10.
Proof. reflexivity. Qed.
Lemma e4m3fn_max : F2R (Float radix2 14 5) = 448%R.
Proof. unfold F2R; cbn [Fnum Fexp]. change (bpow radix2 5) with (IZR 32). rewrite <- mult_IZR. reflexivity. Qed.
Lemma e5m2_prec : fp8_prec (floating_format_desc Float8E5M2) = 3.
Proof. reflexivity. Qed.
Lemma e5m2_unit : floating_compute_emin_desc (floating_format_desc Float8E5M2) - 1 = -17.
Proof. reflexivity. Qed.
Lemma e5m2_max : F2R (Float radix2 7 13) = 57344%R.
Proof. unfold F2R; cbn [Fnum Fexp]. change (bpow radix2 13) with (IZR 8192). rewrite <- mult_IZR. reflexivity. Qed.

(** ** Main results *)

(** 1. Saturating narrowing of any non-NaN input yields a valid, finite FP8 word. *)
Theorem fp8_satfinite_finite : forall source fp8 raw,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  floating_raw_valid_desc (floating_format_desc source) raw ->
  floating_compute_decode_desc (floating_format_desc source) raw <> S754_nan ->
  exists q, floating_compute_format_sat source fp8 NearestEven true raw = Some q /\
    floating_raw_valid_desc (floating_format_desc fp8) q /\
    specfloat_finite (floating_compute_decode_desc (floating_format_desc fp8) q) = true.
Proof.
  intros source fp8 raw Hfp8 Hraw Hnan.
  destruct (fp8_satfinite_exists (floating_format_desc source) (floating_format_desc fp8) raw Hraw)
    as [q [Hq Hvalid]].
  exists q. split; [exact Hq|split; [exact Hvalid|]].
  assert (Hc : exists maxm maxe, fp8_check (floating_format_desc fp8) maxm maxe = true)
    by (destruct Hfp8; subst; eexists _, _; [apply fp8_check_e4m3fn|apply fp8_check_e5m2]).
  destruct Hc as [maxm [maxe Hc]].
  destruct (fp8_source_spec _ _ _ Hc _ _ _ Hq) as [Hfin Hinf]. cbv zeta in Hfin, Hinf.
  destruct (floating_compute_decode_desc (floating_format_desc source) raw) as [s|s| |s m e] eqn:Hd.
  - now apply Hfin.
  - now apply (Hinf s).
  - contradiction.
  - now apply Hfin.
Qed.

(** 2. In range: half an ulp relative, or half the subnormal step absolute. *)
Theorem e4m3fn_satfinite_error : forall source raw q,
  floating_compute_format_sat source Float8E4M3FN NearestEven true raw = Some q ->
  specfloat_finite (floating_compute_decode_desc (floating_format_desc source) raw) = true ->
  let x := specfloat_real (floating_compute_decode_desc (floating_format_desc source) raw) in
  (Rabs x <= 448)%R ->
  (Rabs (specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E4M3FN) q) - x) <=
    Rmax (bpow radix2 (-4) * Rabs x) (bpow radix2 (-10)))%R.
Proof.
  intros source raw q Hq Hf x Hx.
  destruct (fp8_source_spec _ _ _ fp8_check_e4m3fn _ _ _ Hq) as [H _]. cbv zeta in H.
  rewrite e4m3fn_prec, e4m3fn_unit, e4m3fn_max in H.
  exact (proj1 (proj2 (H Hf)) Hx).
Qed.

Theorem e5m2_satfinite_error : forall source raw q,
  floating_compute_format_sat source Float8E5M2 NearestEven true raw = Some q ->
  specfloat_finite (floating_compute_decode_desc (floating_format_desc source) raw) = true ->
  let x := specfloat_real (floating_compute_decode_desc (floating_format_desc source) raw) in
  (Rabs x <= 57344)%R ->
  (Rabs (specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E5M2) q) - x) <=
    Rmax (bpow radix2 (-3) * Rabs x) (bpow radix2 (-17)))%R.
Proof.
  intros source raw q Hq Hf x Hx.
  destruct (fp8_source_spec _ _ _ fp8_check_e5m2 _ _ _ Hq) as [H _]. cbv zeta in H.
  rewrite e5m2_prec, e5m2_unit, e5m2_max in H.
  exact (proj1 (proj2 (H Hf)) Hx).
Qed.

(** 3. Out of range or infinite: the signed largest finite value. *)
Theorem e4m3fn_satfinite_saturates : forall source raw q,
  floating_compute_format_sat source Float8E4M3FN NearestEven true raw = Some q ->
  specfloat_finite (floating_compute_decode_desc (floating_format_desc source) raw) = true ->
  let x := specfloat_real (floating_compute_decode_desc (floating_format_desc source) raw) in
  (448 < Rabs x)%R ->
  specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E4M3FN) q) =
    (if Rlt_bool x 0 then -448 else 448)%R.
Proof.
  intros source raw q Hq Hf x Hx.
  destruct (fp8_source_spec _ _ _ fp8_check_e4m3fn _ _ _ Hq) as [H _]. cbv zeta in H.
  rewrite e4m3fn_max in H.
  exact (proj2 (proj2 (H Hf)) Hx).
Qed.

Theorem e4m3fn_satfinite_infinity : forall source raw q sign,
  floating_compute_format_sat source Float8E4M3FN NearestEven true raw = Some q ->
  floating_compute_decode_desc (floating_format_desc source) raw = S754_infinity sign ->
  specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E4M3FN) q) =
    (if sign then -448 else 448)%R.
Proof.
  intros source raw q sign Hq Hinf.
  destruct (fp8_source_spec _ _ _ fp8_check_e4m3fn _ _ _ Hq) as [_ H]. cbv zeta in H.
  rewrite e4m3fn_max in H.
  exact (proj2 (H sign Hinf)).
Qed.

Theorem e5m2_satfinite_saturates : forall source raw q,
  floating_compute_format_sat source Float8E5M2 NearestEven true raw = Some q ->
  specfloat_finite (floating_compute_decode_desc (floating_format_desc source) raw) = true ->
  let x := specfloat_real (floating_compute_decode_desc (floating_format_desc source) raw) in
  (57344 < Rabs x)%R ->
  specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E5M2) q) =
    (if Rlt_bool x 0 then -57344 else 57344)%R.
Proof.
  intros source raw q Hq Hf x Hx.
  destruct (fp8_source_spec _ _ _ fp8_check_e5m2 _ _ _ Hq) as [H _]. cbv zeta in H.
  rewrite e5m2_max in H.
  exact (proj2 (proj2 (H Hf)) Hx).
Qed.

Theorem e5m2_satfinite_infinity : forall source raw q sign,
  floating_compute_format_sat source Float8E5M2 NearestEven true raw = Some q ->
  floating_compute_decode_desc (floating_format_desc source) raw = S754_infinity sign ->
  specfloat_real (floating_compute_decode_desc (floating_format_desc Float8E5M2) q) =
    (if sign then -57344 else 57344)%R.
Proof.
  intros source raw q sign Hq Hinf.
  destruct (fp8_source_spec _ _ _ fp8_check_e5m2 _ _ _ Hq) as [_ H]. cbv zeta in H.
  rewrite e5m2_max in H.
  exact (proj2 (H sign Hinf)).
Qed.

(** ** 4. Exact widening to Binary32, by evaluation over all 256 encodings *)
Definition sf_units L v : option Z :=
  match v with
  | S754_zero _ => Some 0
  | S754_finite s m e => if L <=? e then Some (cond_Zopp s (Zpos m * 2 ^ (e - L))) else None
  | _ => None
  end.

Lemma sf_units_real : forall L v u, sf_units L v = Some u ->
  specfloat_finite v = true /\ specfloat_real v = (IZR u * bpow radix2 L)%R.
Proof.
  intros L [s|s| |s m e] u H; cbn in H; try discriminate.
  - injection H as <-. split; [reflexivity|]. cbn. ring.
  - destruct (L <=? e) eqn:Hl; [|discriminate]. injection H as <-. apply Z.leb_le in Hl.
    split; [reflexivity|]. cbn [specfloat_real].
    rewrite (F2R_change_exp radix2 L) by lia. rewrite zpower2_pow by lia.
    unfold F2R; cbn [Fnum Fexp].
    replace (cond_Zopp s (Zpos m) * 2 ^ (e - L)) with (cond_Zopp s (Zpos m * 2 ^ (e - L)))
      by (destruct s; cbn [cond_Zopp]; ring).
    reflexivity.
Qed.

Definition fp8_widen_units := -400.

Definition fp8_widen_ok f raw :=
  let v8 := floating_compute_decode_desc (floating_format_desc f) raw in
  match v8 with
  | S754_nan => true
  | _ =>
      match floating_compute_format_sat f Binary32 NearestEven false raw with
      | Some w =>
          let v32 := floating_compute_decode_desc (floating_format_desc Binary32) w in
          match v8, v32 with
          | S754_infinity a, S754_infinity b => Bool.eqb a b
          | _, _ =>
              match sf_units fp8_widen_units v8, sf_units fp8_widen_units v32 with
              | Some a, Some b => a =? b
              | _, _ => false
              end
          end
      | None => false
      end
  end.

Lemma fp8_widen_all : forall f, f = Float8E4M3FN \/ f = Float8E5M2 ->
  zrange_forallb (fp8_widen_ok f) 0 255 = true.
Proof. intros f [-> | ->]; vm_compute; reflexivity. Qed.

Lemma fp8_widen_ok_spec : forall f raw, fp8_widen_ok f raw = true ->
  floating_compute_decode_desc (floating_format_desc f) raw <> S754_nan ->
  exists w, floating_compute_format_sat f Binary32 NearestEven false raw = Some w /\
    ((exists sign, floating_compute_decode_desc (floating_format_desc f) raw = S754_infinity sign /\
       floating_compute_decode_desc (floating_format_desc Binary32) w = S754_infinity sign) \/
     (exists u, sf_units fp8_widen_units (floating_compute_decode_desc (floating_format_desc f) raw) = Some u /\
       sf_units fp8_widen_units (floating_compute_decode_desc (floating_format_desc Binary32) w) = Some u)).
Proof.
  intros f raw Hc Hnan. unfold fp8_widen_ok in Hc. cbv zeta in Hc.
  remember (floating_compute_decode_desc (floating_format_desc f) raw) as v8 eqn:H8.
  destruct (floating_compute_format_sat f Binary32 NearestEven false raw) as [w|];
    [|destruct v8; try contradiction; discriminate].
  exists w. split; [reflexivity|].
  remember (floating_compute_decode_desc (floating_format_desc Binary32) w) as v32 eqn:H32.
  destruct v8 as [a|a| |a m e]; [| |contradiction|].
  - right. cbn [sf_units] in Hc |- *. destruct (sf_units fp8_widen_units v32) as [b|]; [|discriminate].
    apply Z.eqb_eq in Hc. subst b. now exists 0.
  - left. exists a. split; [reflexivity|].
    destruct v32 as [b|b| |b n g]; try discriminate.
    apply Bool.eqb_prop in Hc. now subst b.
  - right. cbn [sf_units] in Hc |- *.
    destruct (fp8_widen_units <=? e); [|cbn in Hc; discriminate].
    destruct (sf_units fp8_widen_units v32) as [b|]; [|discriminate].
    apply Z.eqb_eq in Hc. subst b. eauto.
Qed.

Theorem fp8_widen_exact : forall fp8 raw,
  fp8 = Float8E4M3FN \/ fp8 = Float8E5M2 ->
  floating_raw_valid_desc (floating_format_desc fp8) raw ->
  floating_compute_decode_desc (floating_format_desc fp8) raw <> S754_nan ->
  exists w, floating_compute_format_sat fp8 Binary32 NearestEven false raw = Some w /\
    specfloat_real (floating_compute_decode_desc (floating_format_desc Binary32) w) =
      specfloat_real (floating_compute_decode_desc (floating_format_desc fp8) raw) /\
    specfloat_finite (floating_compute_decode_desc (floating_format_desc Binary32) w) =
      specfloat_finite (floating_compute_decode_desc (floating_format_desc fp8) raw) /\
    (forall sign, floating_compute_decode_desc (floating_format_desc fp8) raw = S754_infinity sign ->
      floating_compute_decode_desc (floating_format_desc Binary32) w = S754_infinity sign).
Proof.
  intros fp8 raw Hfp8 Hraw Hnan.
  assert (Hr : 0 <= raw <= 255)
    by (unfold floating_raw_valid_desc in Hraw; destruct Hfp8; subst; cbn in Hraw; lia).
  pose proof (zrange_forallb_spec _ _ _ (fp8_widen_all fp8 Hfp8) raw Hr) as Hc.
  destruct (fp8_widen_ok_spec fp8 raw Hc Hnan) as [w [Hw [[sign [H8 H32]]|[u [H8 H32]]]]];
    exists w; split; [exact Hw| |exact Hw|].
  - rewrite H8, H32. repeat split. intros s Hs. exact Hs.
  - destruct (sf_units_real _ _ _ H8) as [F8 R8], (sf_units_real _ _ _ H32) as [F32 R32].
    rewrite R8, R32, F8, F32. split; [reflexivity|split; [reflexivity|]].
    intros s Hs. rewrite Hs in F8. discriminate.
Qed.
