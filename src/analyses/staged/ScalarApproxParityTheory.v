(** * Unified A100 (sm_80) & H100 (sm_90a) Scalar Approx Parity Theory

    100% pure [ZArith] / [Closed under the global context] (zero axioms, zero
    [Reals]/[Flocq] imports) unifying Ampere ([sm_80]) and Hopper ([sm_90a])
    premises across all four integer-specified scalar approximations:
    1. [rsqrt.approx.f32] ([a100_v0.Rsqrt] <-> [h100_v0.Rsqrt]):
       parity, validity, exact-integer witness points, constructive total
       satisfiability witness via [Z.sqrt], and refutation counterexample;
    2. [div.approx.f32] ([a100_v0.Division] <-> [h100_v0.Division]):
       parity, validity, signed-zero ordering, exact-integer witness points,
       constructive total satisfiability witness (proving IEEE-754 RNE division
       is always finite on [|a| < 2^127, 1 <= b <= 2^126]), and refutations;
    3. [sin.approx.f32] ([PtxSinCosApprox], [SfuArchA100] <-> [SfuArchH100]):
       architecture parity, special-value handling, exact-integer witness points,
       constructive total satisfiability witness for any bounded oracle, and
       concrete refutation counterexamples;
    4. [cos.approx.f32] ([PtxSinCosApprox], [SfuArchA100] <-> [SfuArchH100]):
       architecture parity, special-value handling, exact-integer witness points,
       constructive total satisfiability witness for any bounded oracle, and
       concrete refutation counterexamples. *)
From Stdlib Require Import ZArith.ZArith Bool.Bool Floats.SpecFloat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute FloatingHardware.
From Kcert.Spec.profiles.a100_v0 Require Import Rsqrt Division.
From Kcert.Spec.profiles.h100_v0 Require Import Rsqrt Division.
From Kcert.Spec.target Require Import PtxSinCosApprox.
Local Open Scope Z_scope.

(** ** 0. Shared Exact FP32 Bit-Packing Helpers *)

Lemma fp32_pack_unpack_normal : forall (neg : bool) (exp frac : Z),
  1 <= exp < 255 -> 0 <= frac < 2 ^ 23 ->
  let w := (if neg then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac in
  floating_raw_valid Binary32 w /\
  fp32_hw_negative w = neg /\
  fp32_hw_class w = FloatingNormal /\
  fp32_hw_magnitude w = frac + 2 ^ 23 /\
  fp32_hw_scale w = exp - 150 /\
  fp32_hw_units w = (frac + 2 ^ 23) * 2 ^ (exp - 1).
Proof.
  intros neg exp frac Hexp Hfrac w.
  assert (Hw_b : 0 <= w < 2 ^ 32) by (unfold w; destruct neg; lia).
  assert (Hfrac_eq : w mod 2 ^ 23 = frac).
  { unfold w.
    replace ((if neg then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac)
      with (frac + ((if neg then 2 ^ 8 else 0) + exp) * 2 ^ 23) by (destruct neg; ring).
    rewrite Z.mod_add by lia. apply Z.mod_small; lia. }
  assert (Hdiv23 : w / 2 ^ 23 = (if neg then 2 ^ 8 else 0) + exp).
  { unfold w.
    replace ((if neg then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac)
      with (frac + ((if neg then 2 ^ 8 else 0) + exp) * 2 ^ 23) by (destruct neg; ring).
    rewrite Z.div_add by lia. rewrite Z.div_small by lia. lia. }
  assert (Hexp_eq : (w / 2 ^ 23) mod 2 ^ 8 = exp).
  { rewrite Hdiv23. destruct neg.
    - replace (2 ^ 8 + exp) with (exp + 1 * 2 ^ 8) by ring.
      rewrite Z.mod_add by lia. apply Z.mod_small; lia.
    - rewrite Z.add_0_l. apply Z.mod_small; lia. }
  assert (Hsign_eq : (2 ^ 31 <=? w) = neg).
  { unfold w. destruct neg; [apply Z.leb_le | apply Z.leb_gt]; lia. }
  assert (Hexp0 : (exp =? 0) = false) by (apply Z.eqb_neq; lia).
  assert (Hexp255 : (exp =? 255) = false) by (apply Z.eqb_neq; lia).
  unfold floating_raw_valid, fp32_hw_negative, fp32_hw_class, fp32_hw_units,
         fp32_hw_magnitude, fp32_hw_scale,
         floating_unpack, floating_unpack_desc, floating_classify, floating_classify_desc; cbn.
  change 8388608 with (2 ^ 23) in *.
  change 256 with (2 ^ 8) in *.
  change 2147483648 with (2 ^ 31) in *.
  change 4294967296 with (2 ^ 32) in *.
  rewrite Hfrac_eq, Hexp_eq, Hsign_eq, Hexp0, Hexp255.
  repeat split; try reflexivity; try lia.
  f_equal. f_equal. lia.
Qed.

(** ** 1. [rsqrt.approx.f32] A100 <-> H100 Parity, Totality, and Refutation *)

Theorem rsqrt_approx_normal_parity : forall x,
  a100_rsqrt_fp32_normal x <-> h100_rsqrt_fp32_normal x.
Proof. intro x; reflexivity. Qed.

Theorem rsqrt_approx_permitted_parity : forall x y,
  a100_rsqrt_fp32_permitted x y <-> h100_rsqrt_fp32_permitted x y.
Proof. intros x y; reflexivity. Qed.

Theorem rsqrt_approx_conformance_parity : forall native,
  a100_rsqrt_fp32_positive_normal_conformance native <->
  (forall x y, h100_rsqrt_fp32_normal x -> native x y -> h100_rsqrt_fp32_permitted x y).
Proof. intro native; reflexivity. Qed.

Theorem rsqrt_approx_witnesses_both_archs :
  a100_rsqrt_fp32_permitted fp32_hw_one fp32_hw_one /\
  a100_rsqrt_fp32_permitted 0x01020000 0x5eb39f18 /\
  a100_rsqrt_fp32_permitted 151126016 1521721112 /\
  h100_rsqrt_fp32_permitted 0x01020000 0x5eb39f18 /\
  h100_rsqrt_fp32_permitted 151126016 1521721112.
Proof. repeat split; vm_compute; repeat split; congruence. Qed.

Definition rsqrt_ref_fn (x : Z) : Z :=
  let u := fp32_hw_units x in
  let t := Z.sqrt (2 ^ 447 / u) in
  let l := Z.log2 t in
  let m := t / 2 ^ (l - 23) in
  (l - 22) * 2 ^ 23 + (m - 2 ^ 23).

Lemma rsqrt_normal_units_bounds : forall x,
  a100_rsqrt_fp32_normal x ->
  2 ^ 23 <= fp32_hw_units x < 2 ^ 277.
Proof.
  intros x [Hlo Hhi].
  unfold fp32_hw_units, fp32_hw_magnitude, fp32_hw_scale, floating_unpack, floating_unpack_desc; cbn.
  set (exp := (x / 8388608) mod 256).
  set (frac := x mod 8388608).
  assert (Hdiv : 1 <= x / 8388608 < 255).
  { split; [apply Z.div_le_lower_bound | apply Z.div_lt_upper_bound]; lia. }
  assert (Hexp : exp = x / 8388608) by (unfold exp; apply Z.mod_small; lia).
  assert (Hexp_b : 1 <= exp < 255) by lia.
  assert (Hexp0 : (exp =? 0) = false) by (apply Z.eqb_neq; lia).
  assert (Hfrac_b : 0 <= frac < 8388608) by (unfold frac; apply Z.mod_pos_bound; lia).
  rewrite Hexp0.
  replace (exp - 150 + 149) with (exp - 1) by lia.
  assert (Hpow_lo : 1 <= 2 ^ (exp - 1)) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  assert (Hpow_hi : 2 ^ (exp - 1) <= 2 ^ 253) by (apply Z.pow_le_mono_r; lia).
  change 8388608 with (2 ^ 23) in *.
  split.
  - assert (H1 : 2 ^ 23 * 1 <= (frac + 2 ^ 23) * 2 ^ (exp - 1))
      by (apply Z.mul_le_mono_nonneg; lia).
    lia.
  - assert (H2 : (frac + 2 ^ 23) * 2 ^ (exp - 1) < 2 ^ 24 * 2 ^ (exp - 1))
      by (apply Z.mul_lt_mono_pos_r; lia).
    assert (H3 : 2 ^ 24 * 2 ^ (exp - 1) <= 2 ^ 24 * 2 ^ 253)
      by (apply Z.mul_le_mono_nonneg_l; lia).
    change (2 ^ 24 * 2 ^ 253) with (2 ^ 277) in H3. lia.
Qed.

Lemma rsqrt_ref_fn_permitted : forall x,
  a100_rsqrt_fp32_normal x ->
  a100_rsqrt_fp32_permitted x (rsqrt_ref_fn x).
Proof.
  intros x Hx.
  pose proof (rsqrt_normal_units_bounds x Hx) as [Hu_lo Hu_hi].
  set (u := fp32_hw_units x) in *.
  set (q := 2 ^ 447 / u).
  assert (Hq_lo : 2 ^ 170 <= q).
  { unfold q. apply Z.div_le_lower_bound; [lia|].
    assert (Hu_le : u <= 2 ^ 277) by lia.
    change (2 ^ 447) with (2 ^ 277 * 2 ^ 170).
    apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact Hu_le]. }
  assert (Hq_hi : q <= 2 ^ 424).
  { unfold q. apply Z.div_le_upper_bound; [lia|].
    change (2 ^ 447) with (2 ^ 23 * 2 ^ 424).
    apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact Hu_lo]. }
  set (t := Z.sqrt q).
  pose proof (Z.sqrt_spec q ltac:(pose proof (Z.pow_pos_nonneg 2 170 ltac:(lia) ltac:(lia)); lia))
    as [Ht_lo Ht_hi].
  fold t in Ht_lo, Ht_hi.
  assert (Ht_ge : 2 ^ 85 <= t).
  { unfold t. change (2 ^ 85) with (Z.sqrt (2 ^ 170)).
    apply Z.sqrt_le_mono; exact Hq_lo. }
  assert (Ht_le : t <= 2 ^ 212).
  { unfold t. change (2 ^ 212) with (Z.sqrt (2 ^ 424)).
    apply Z.sqrt_le_mono; exact Hq_hi. }
  set (l := Z.log2 t).
  assert (Hl_lo : 85 <= l).
  { unfold l. change 85 with (Z.log2 (2 ^ 85)). apply Z.log2_le_mono; exact Ht_ge. }
  assert (Hl_hi : l <= 212).
  { unfold l. change 212 with (Z.log2 (2 ^ 212)). apply Z.log2_le_mono; exact Ht_le. }
  pose proof (Z.log2_spec t ltac:(pose proof (Z.pow_pos_nonneg 2 85 ltac:(lia) ltac:(lia)); lia))
    as [Htl_lo Htl_hi].
  fold l in Htl_lo, Htl_hi.
  set (s := l - 23).
  set (P := 2 ^ s).
  assert (HP_pos : 0 < P) by (unfold P, s; apply Z.pow_pos_nonneg; lia).
  assert (H2l : 2 ^ l = 2 ^ 23 * P) by (unfold P, s; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  assert (H2l1 : 2 ^ (l + 1) = 2 ^ 24 * P) by (unfold P, s; rewrite <- Z.pow_add_r by lia; f_equal; lia).
  set (m := t / P).
  assert (Hm_lo : 2 ^ 23 <= m) by (unfold m; apply Z.div_le_lower_bound; lia).
  assert (Hm_hi : m < 2 ^ 24) by (unfold m; apply Z.div_lt_upper_bound; lia).
  pose proof (Z.div_mod t P ltac:(lia)) as Htm.
  pose proof (Z.mod_pos_bound t P HP_pos) as Htm_b.
  assert (Hy_pack :
    let w := 0 + (l - 22) * 2 ^ 23 + (m - 2 ^ 23) in
    floating_raw_valid Binary32 w /\
    fp32_hw_negative w = false /\
    fp32_hw_class w = FloatingNormal /\
    fp32_hw_magnitude w = (m - 2 ^ 23) + 2 ^ 23 /\
    fp32_hw_scale w = (l - 22) - 150 /\
    fp32_hw_units w = ((m - 2 ^ 23) + 2 ^ 23) * 2 ^ ((l - 22) - 1)).
  { apply (fp32_pack_unpack_normal false (l - 22) (m - 2 ^ 23)); lia. }
  destruct Hy_pack as [_ [_ [_ [_ [_ Hy_u]]]]].
  change (0 + (l - 22) * 2 ^ 23 + (m - 2 ^ 23)) with ((l - 22) * 2 ^ 23 + (m - 2 ^ 23)) in Hy_u.
  replace (rsqrt_ref_fn x) with ((l - 22) * 2 ^ 23 + (m - 2 ^ 23)) by reflexivity.
  set (y := (l - 22) * 2 ^ 23 + (m - 2 ^ 23)) in *.
  assert (Hy_norm : a100_rsqrt_fp32_normal y) by (unfold a100_rsqrt_fp32_normal, y; lia).
  assert (Hy_units : fp32_hw_units y = m * P).
  { rewrite Hy_u. unfold P, s. f_equal; [lia | f_equal; lia]. }
  set (Y := fp32_hw_units y) in *.
  assert (HY_pos : 0 < Y) by (rewrite Hy_units; apply Z.mul_pos_pos; lia).
  assert (HY_le_t : Y <= t) by (rewrite Hy_units; nia).
  assert (Ht_lt_Y : t < Y + P) by (rewrite Hy_units; nia).
  assert (HP_le_Y : 2 ^ 23 * P <= Y) by (rewrite Hy_units; apply Z.mul_le_mono_nonneg_r; lia).
  assert (H1_le_P : 1 <= P) by lia.
  unfold a100_rsqrt_fp32_permitted. fold u.
  set (d := a100_rsqrt_fp32_allowance_denominator).
  set (e := a100_rsqrt_fp32_allowance_numerator).
  split; [exact Hx | split; [exact Hy_norm |]].
  split.
  - (* Lower bound: (d - e)^2 * 2^447 <= u * Y^2 * d^2 *)
    assert (Hu_t1 : 2 ^ 447 <= u * (t + 1) ^ 2).
    { pose proof (Z.div_mod (2 ^ 447) u ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (2 ^ 447) u ltac:(lia)) as Hdmb.
      fold q in Hdm.
      assert (Hq_lt : q + 1 <= (t + 1) * (t + 1)) by lia.
      replace ((t + 1) ^ 2) with ((t + 1) * (t + 1)) by ring.
      assert (Hmul : u * (q + 1) <= u * ((t + 1) * (t + 1)))
        by (apply Z.mul_le_mono_nonneg_l; lia).
      lia. }
    assert (Hlin : (d - e) * (t + 1) <= d * Y).
    { assert (He_val : e = 8990688) by reflexivity.
      assert (Hd_val : d = 2 ^ 46) by reflexivity.
      assert (Ht1_le : t + 1 <= Y + P) by lia.
      assert (H23 : (d - e) * P <= e * Y).
      { assert (Hcoeff : d - e <= e * 2 ^ 23) by (rewrite Hd_val, He_val; vm_compute; discriminate).
        assert (H1 : (d - e) * P <= (e * 2 ^ 23) * P) by (apply Z.mul_le_mono_nonneg_r; lia).
        assert (H2 : (e * 2 ^ 23) * P = e * (2 ^ 23 * P)) by ring.
        assert (H3 : e * (2 ^ 23 * P) <= e * Y) by (apply Z.mul_le_mono_nonneg_l; lia).
        lia. }
      assert (Hstep : (d - e) * (t + 1) <= (d - e) * (Y + P))
        by (apply Z.mul_le_mono_nonneg_l; [rewrite Hd_val, He_val; vm_compute; discriminate | exact Ht1_le]).
      nia. }
    assert (Hsq : ((d - e) * (t + 1)) ^ 2 <= (d * Y) ^ 2).
    { rewrite !Z.pow_2_r. apply Z.mul_le_mono_nonneg; [| exact Hlin | | exact Hlin];
        apply Z.mul_nonneg_nonneg; [unfold d, e; vm_compute; discriminate | lia | unfold d, e; vm_compute; discriminate | lia]. }
    assert (Hsq' : (d - e) ^ 2 * (t + 1) ^ 2 <= Y ^ 2 * d ^ 2)
      by (replace ((d - e) ^ 2 * (t + 1) ^ 2) with (((d - e) * (t + 1)) ^ 2) by ring;
          replace (Y ^ 2 * d ^ 2) with ((d * Y) ^ 2) by ring; exact Hsq).
    assert (H1 : (d - e) ^ 2 * 2 ^ 447 <= (d - e) ^ 2 * (u * (t + 1) ^ 2))
      by (apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; unfold d, e; vm_compute; discriminate | exact Hu_t1]).
    assert (H2 : u * ((d - e) ^ 2 * (t + 1) ^ 2) <= u * (Y ^ 2 * d ^ 2))
      by (apply Z.mul_le_mono_nonneg_l; lia).
    replace ((d - e) ^ 2 * (u * (t + 1) ^ 2)) with (u * ((d - e) ^ 2 * (t + 1) ^ 2)) in H1 by ring.
    replace (u * (Y ^ 2 * d ^ 2)) with (u * Y ^ 2 * d ^ 2) in H2 by ring.
    exact (Z.le_trans _ _ _ H1 H2).
  - (* Upper bound: u * Y^2 * d^2 <= (d + e)^2 * 2^447 *)
    assert (HY2 : Y ^ 2 <= t * t).
    { rewrite Z.pow_2_r. apply Z.mul_le_mono_nonneg; lia. }
    assert (HuY2 : u * Y ^ 2 <= 2 ^ 447).
    { assert (H1 : u * Y ^ 2 <= u * q) by (apply Z.mul_le_mono_nonneg_l; lia).
      pose proof (Z.div_mod (2 ^ 447) u ltac:(lia)) as Hdm.
      pose proof (Z.mod_pos_bound (2 ^ 447) u ltac:(lia)) as Hdmb.
      fold q in Hdm. lia. }
    assert (Hd_le : d ^ 2 <= (d + e) ^ 2).
    { rewrite !Z.pow_2_r. apply Z.mul_le_mono_nonneg; unfold d, e; vm_compute; discriminate. }
    assert (H1 : u * Y ^ 2 * d ^ 2 <= 2 ^ 447 * d ^ 2)
      by (apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; unfold d, a100_rsqrt_fp32_allowance_denominator; lia | exact HuY2]).
    assert (H2 : 2 ^ 447 * d ^ 2 <= 2 ^ 447 * (d + e) ^ 2)
      by (apply Z.mul_le_mono_nonneg_l; [apply Z.pow_nonneg; lia | exact Hd_le]).
    rewrite (Z.mul_comm ((d + e) ^ 2) (2 ^ 447)).
    exact (Z.le_trans _ _ _ H1 H2).
Qed.

Theorem a100_rsqrt_fp32_conformance_satisfiable :
  exists dev : Z -> Z -> Prop,
    (forall x, a100_rsqrt_fp32_normal x -> exists y, dev x y) /\
    a100_rsqrt_fp32_positive_normal_conformance dev.
Proof.
  exists (fun x y => y = rsqrt_ref_fn x). split.
  - intros x _. exists (rsqrt_ref_fn x). reflexivity.
  - intros x y Hx ->. apply rsqrt_ref_fn_permitted; exact Hx.
Qed.

Theorem a100_rsqrt_fp32_refutation :
  ~ a100_rsqrt_fp32_permitted fp32_hw_one 0x40000000.
Proof.
  unfold a100_rsqrt_fp32_permitted. intros [_ [_ [_ Hhi]]].
  revert Hhi. vm_compute. intro H; exact (H eq_refl).
Qed.

(** ** 2. [div.approx.f32] A100 <-> H100 Parity, Totality, and Refutation *)

Theorem div_approx_permitted_parity : forall a b y,
  a100_div_fp32_permitted a b y <-> h100_div_fp32_permitted a b y.
Proof. intros a b y; reflexivity. Qed.

Theorem div_approx_conformance_parity : forall native,
  a100_div_fp32_swish_conformance native <->
  (forall a b y, h100_div_fp32_numerator a -> h100_div_fp32_denominator b ->
     native a b y -> h100_div_fp32_permitted a b y).
Proof. intro native; reflexivity. Qed.

Theorem a100_div_fp32_numerator_finite : forall a,
  a100_div_fp32_numerator a -> a100_div_fp32_finite a.
Proof. intros a [A Range]; split; [exact A | lia]. Qed.

Theorem a100_div_fp32_permitted_valid : forall a b y,
  a100_div_fp32_permitted a b y ->
  floating_raw_valid Binary32 a /\ floating_raw_valid Binary32 b /\ floating_raw_valid Binary32 y.
Proof.
  intros a b y [[AV _] [Range [[YV _] _]]].
  split; [exact AV | split; [| exact YV]].
  unfold a100_div_fp32_denominator in Range. change (0 <= b < 4294967296). lia.
Qed.

Theorem a100_div_fp32_signed_zero :
  a100_div_fp32_word_order fp32_hw_negative_zero = a100_div_fp32_word_order 0.
Proof. reflexivity. Qed.

Theorem a100_div_fp32_witnesses :
  a100_div_fp32_permitted fp32_hw_one fp32_hw_one fp32_hw_one /\
  a100_div_fp32_permitted 2 1073741824 1 /\
  a100_div_fp32_permitted 3212836864 1073741824 3204448256 /\
  a100_div_fp32_permitted 2112545569 1911357249 1266530447.
Proof.
  split; [| split; [| split]].
  - refine (conj _ (conj _ (conj _ (ex_intro _ 1065353216 _)))); vm_compute; repeat split; congruence.
  - refine (conj _ (conj _ (conj _ (ex_intro _ 1 _)))); vm_compute; repeat split; congruence.
  - refine (conj _ (conj _ (conj _ (ex_intro _ 3204448256 _)))); vm_compute; repeat split; congruence.
  - refine (conj _ (conj _ (conj _ (ex_intro _ 1266530449 _)))); vm_compute; repeat split; congruence.
Qed.

(** Pure [ZArith] proof that IEEE-754 nearest-even division [a / b] is always
    finite for [|a| < 2^127] and [1 <= b <= 2^126], yielding constructive
    totality for [a100_div_fp32_swish_conformance]. *)

Lemma Zdigits2_pos_bounds : forall p : positive,
  2 ^ (Zdigits2 (Zpos p) - 1) <= Zpos p < 2 ^ Zdigits2 (Zpos p).
Proof.
  induction p as [p IH | p IH |].
  - cbn [Zdigits2 digits2_pos] in *. rewrite Pos2Z.inj_succ.
    change (Zpos p~1) with (2 * Zpos p + 1).
    assert (Hd : 1 <= Zpos (digits2_pos p)) by lia.
    replace (Z.succ (Zpos (digits2_pos p)) - 1) with (Zpos (digits2_pos p)) by lia.
    rewrite Z.pow_succ_r by lia.
    assert (Hp2 : 2 ^ Zpos (digits2_pos p) = 2 * 2 ^ (Zpos (digits2_pos p) - 1))
      by (replace (Zpos (digits2_pos p)) with (Z.succ (Zpos (digits2_pos p) - 1)) at 1 by lia;
          apply Z.pow_succ_r; lia).
    lia.
  - cbn [Zdigits2 digits2_pos] in *. rewrite Pos2Z.inj_succ.
    change (Zpos p~0) with (2 * Zpos p).
    assert (Hd : 1 <= Zpos (digits2_pos p)) by lia.
    replace (Z.succ (Zpos (digits2_pos p)) - 1) with (Zpos (digits2_pos p)) by lia.
    rewrite Z.pow_succ_r by lia.
    assert (Hp2 : 2 ^ Zpos (digits2_pos p) = 2 * 2 ^ (Zpos (digits2_pos p) - 1))
      by (replace (Zpos (digits2_pos p)) with (Z.succ (Zpos (digits2_pos p) - 1)) at 1 by lia;
          apply Z.pow_succ_r; lia).
    lia.
  - cbn. lia.
Qed.

Lemma Zdigits2_le_of_lt_pow2 : forall x n,
  0 <= x -> 0 <= n -> x < 2 ^ n -> Zdigits2 x <= n.
Proof.
  intros x n Hx Hn Hlt. destruct x as [|p|p]; [cbn; lia | | lia].
  pose proof (Zdigits2_pos_bounds p) as [Hlo _].
  destruct (Z.le_gt_cases (Zdigits2 (Zpos p)) n) as [Hle | Hgt]; [exact Hle|].
  assert (Hpow : 2 ^ n <= 2 ^ (Zdigits2 (Zpos p) - 1)) by (apply Z.pow_le_mono_r; lia).
  lia.
Qed.

Lemma shr_1_m_nonneg : forall mrs,
  0 <= shr_m mrs ->
  shr_m (shr_1 mrs) = shr_m mrs / 2.
Proof.
  intros [m r s] Hm. cbn in *.
  destruct m as [|p|p]; [reflexivity | | lia].
  destruct p as [p|p|]; cbn; [| | reflexivity].
  - replace (Zpos p~1) with (1 + Zpos p * 2) by lia. rewrite Z.div_add, Z.div_small by lia; lia.
  - replace (Zpos p~0) with (Zpos p * 2) by lia. rewrite Z.div_mul by lia; reflexivity.
Qed.

Lemma iter_pos_shr_1_m : forall p mrs,
  0 <= shr_m mrs ->
  shr_m (iter_pos shr_1 p mrs) = shr_m mrs / 2 ^ (Zpos p).
Proof.
  induction p as [p IH | p IH |]; intros mrs Hm; cbn [iter_pos].
  - assert (H0 : 0 <= shr_m (shr_1 mrs)) by (rewrite shr_1_m_nonneg by exact Hm; apply Z.div_pos; lia).
    assert (H1 : 0 <= shr_m (iter_pos shr_1 p (shr_1 mrs)))
      by (rewrite IH by exact H0; apply Z.div_pos; [exact H0 | apply Z.pow_pos_nonneg; lia]).
    rewrite IH by exact H1. rewrite IH by exact H0. rewrite shr_1_m_nonneg by exact Hm.
    pose proof (Z.pow_pos_nonneg 2 (Zpos p) ltac:(lia) ltac:(lia)).
    rewrite !Z.div_div by lia.
    replace (Zpos p~1) with (1 + Zpos p + Zpos p) by lia.
    rewrite !Z.pow_add_r by lia. f_equal; change (2 ^ 1) with 2; ring.
  - assert (H1 : 0 <= shr_m (iter_pos shr_1 p mrs))
      by (rewrite IH by exact Hm; apply Z.div_pos; [exact Hm | apply Z.pow_pos_nonneg; lia]).
    rewrite IH by exact H1. rewrite IH by exact Hm.
    pose proof (Z.pow_pos_nonneg 2 (Zpos p) ltac:(lia) ltac:(lia)).
    rewrite Z.div_div by lia.
    replace (Zpos p~0) with (Zpos p + Zpos p) by lia.
    rewrite Z.pow_add_r by lia. reflexivity.
  - change (2 ^ 1) with 2. apply shr_1_m_nonneg; exact Hm.
Qed.

Lemma shr_record_of_loc_m : forall m l, shr_m (shr_record_of_loc m l) = m.
Proof. intros m [|[]]; reflexivity. Qed.

Lemma shr_fexp_bounds : forall m e l,
  0 <= m -> e <= 103 -> Zdigits2 m + e <= 127 ->
  let '(mrs', e') := shr_fexp 24 128 m e l in
  0 <= shr_m mrs' < 2 ^ 24 /\ e' <= 103.
Proof.
  intros m e l Hm He Hde.
  unfold shr_fexp, shr.
  set (fe := fexp 24 128 (Zdigits2 m + e)).
  assert (Hfe : fe <= 103) by (unfold fe, fexp, emin; lia).
  destruct (fe - e) as [|p|p] eqn:Esh.
  - rewrite shr_record_of_loc_m. split; [| exact He].
    assert (Hdm : Zdigits2 m <= 24) by (unfold fe, fexp, emin in *; lia).
    destruct m as [|pm|pm]; [lia | | lia].
    pose proof (Zdigits2_pos_bounds pm) as [_ Hlt].
    assert (Hpow : 2 ^ Zdigits2 (Zpos pm) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia).
    lia.
  - rewrite iter_pos_shr_1_m, shr_record_of_loc_m by (rewrite shr_record_of_loc_m; exact Hm).
    split; [| lia].
    split; [apply Z.div_pos; [exact Hm | apply Z.pow_pos_nonneg; lia] |].
    apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
    destruct m as [|pm|pm]; [pose proof (Z.pow_pos_nonneg 2 (Zpos p) ltac:(lia) ltac:(lia)); lia | | lia].
    pose proof (Zdigits2_pos_bounds pm) as [_ Hlt].
    assert (Hle : Zdigits2 (Zpos pm) <= 24 + Zpos p) by (unfold fe, fexp, emin in *; lia).
    assert (Hpow : 2 ^ Zdigits2 (Zpos pm) <= 2 ^ (24 + Zpos p)) by (apply Z.pow_le_mono_r; lia).
    rewrite Z.pow_add_r in Hpow by lia. lia.
  - rewrite shr_record_of_loc_m. split; [| exact He].
    assert (Hdm : Zdigits2 m <= 24) by (unfold fe, fexp, emin in *; lia).
    destruct m as [|pm|pm]; [lia | | lia].
    pose proof (Zdigits2_pos_bounds pm) as [_ Hlt].
    assert (Hpow : 2 ^ Zdigits2 (Zpos pm) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia).
    lia.
Qed.

Lemma shr_fexp_step2_bounds : forall m e,
  0 <= m <= 2 ^ 24 -> e <= 103 ->
  let '(mrs'', e'') := shr_fexp 24 128 m e loc_Exact in
  0 <= shr_m mrs'' < 2 ^ 24 /\ e'' <= 104.
Proof.
  intros m e Hm He.
  assert (Hdm : Zdigits2 m <= 25).
  { apply Zdigits2_le_of_lt_pow2; [lia | lia | change (2 ^ 25) with (2 * 2 ^ 24); lia]. }
  unfold shr_fexp, shr.
  set (fe := fexp 24 128 (Zdigits2 m + e)).
  assert (Hfe : fe <= 104) by (unfold fe, fexp, emin; lia).
  destruct (fe - e) as [|p|p] eqn:Esh; cbn [shr_record_of_loc shr_m].
  - split; [| lia].
    assert (Hd24 : Zdigits2 m <= 24) by (unfold fe, fexp, emin in *; lia).
    destruct m as [|pm|pm]; [lia | | lia].
    pose proof (Zdigits2_pos_bounds pm) as [_ Hlt].
    assert (Hpow : 2 ^ Zdigits2 (Zpos pm) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia). lia.
  - rewrite iter_pos_shr_1_m by (cbn; lia). cbn [shr_m].
    split; [| lia].
    split; [apply Z.div_pos; [lia | apply Z.pow_pos_nonneg; lia] |].
    apply Z.div_lt_upper_bound; [apply Z.pow_pos_nonneg; lia |].
    assert (H1 : 2 <= 2 ^ Zpos p) by (change 2 with (2 ^ 1); apply Z.pow_le_mono_r; lia).
    lia.
  - split; [| lia].
    assert (Hd24 : Zdigits2 m <= 24) by (unfold fe, fexp, emin in *; lia).
    destruct m as [|pm|pm]; [lia | | lia].
    pose proof (Zdigits2_pos_bounds pm) as [_ Hlt].
    assert (Hpow : 2 ^ Zdigits2 (Zpos pm) <= 2 ^ 24) by (apply Z.pow_le_mono_r; lia). lia.
Qed.

Lemma choice_mode_ne_bounds : forall sx m l,
  0 <= m < 2 ^ 24 -> 0 <= BinarySingleNaN.choice_mode BinarySingleNaN.mode_NE sx m l <= 2 ^ 24.
Proof.
  intros sx m l Hm. unfold BinarySingleNaN.choice_mode.
  destruct l as [|[]]; cbn; try lia.
  destruct (Z.even m); cbn; lia.
Qed.

Lemma floating_compute_encode_finite_is_finite : forall sx (m : positive) e,
  Zpos m < 2 ^ 24 -> -149 <= e <= 104 ->
  a100_div_fp32_finite (floating_compute_encode Binary32 (S754_finite sx m e)).
Proof.
  intros sx m e Hm He.
  split; [apply floating_compute_encode_valid|].
  unfold floating_compute_encode, floating_compute_encode_unchecked.
  change (floating_capacity Binary32) with (2 ^ 32).
  change (floating_compute_fraction Binary32) with 23.
  change (floating_compute_exponent Binary32) with 8.
  change (floating_compute_emin Binary32) with (-149).
  unfold Bits.join_bits.
  change (2 ^ 23) with 8388608 in *. change (2 ^ 8) with 256.
  destruct (Z.leb 0 (Zpos m - 8388608)) eqn:Enorm.
  - apply Z.leb_le in Enorm.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 23) with 8388608.
    set (exp := e - -149 + 1). assert (Hexp : 1 <= exp <= 254) by (unfold exp; lia).
    set (frac := Zpos m - 8388608). assert (Hfrac : 0 <= frac < 8388608) by (unfold frac; lia).
    destruct sx.
    + rewrite (Z.mod_small ((256 + exp) * 8388608 + frac) (2 ^ 32)) by lia.
      replace ((256 + exp) * 8388608 + frac) with ((exp * 8388608 + frac) + 1 * 2 ^ 31) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
    + rewrite (Z.mod_small ((0 + exp) * 8388608 + frac) (2 ^ 32)) by lia.
      rewrite Z.mod_small by lia. lia.
  - apply Z.leb_gt in Enorm.
    rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 23) with 8388608.
    destruct sx.
    + rewrite (Z.mod_small ((256 + 0) * 8388608 + Zpos m) (2 ^ 32)) by lia.
      replace ((256 + 0) * 8388608 + Zpos m) with (Zpos m + 1 * 2 ^ 31) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. lia.
    + rewrite (Z.mod_small ((0 + 0) * 8388608 + Zpos m) (2 ^ 32)) by lia.
      rewrite Z.mod_small by lia. lia.
Qed.

Lemma shr_fexp_emin_ge : forall m e l,
  -149 <= snd (shr_fexp 24 128 m e l).
Proof.
  intros m e l. unfold shr_fexp, shr.
  set (fe := fexp 24 128 (Zdigits2 m + e)).
  assert (Hfe : -149 <= fe) by (unfold fe, fexp, emin; lia).
  destruct (fe - e) eqn:E; cbn; lia.
Qed.

Theorem a100_div_fp32_rounded_finite : forall a b,
  a100_div_fp32_numerator a ->
  a100_div_fp32_denominator b ->
  exists r, a100_div_fp32_rounded a b = Some r /\ a100_div_fp32_finite r.
Proof.
  intros a b [Ha_v Ha_mag] Hb.
  assert (Hb_v : floating_raw_valid Binary32 b)
    by (unfold a100_div_fp32_denominator, floating_raw_valid in *; cbn; lia).
  unfold a100_div_fp32_rounded, floating_compute_binary.
  rewrite (proj2 (floating_raw_validb_spec Binary32 a) Ha_v).
  rewrite (proj2 (floating_raw_validb_spec Binary32 b) Hb_v).
  cbn [andb]. eexists; split; [reflexivity|].
  (* Analyze decode of a and b *)
  set (da := floating_compute_decode Binary32 a).
  set (db := floating_compute_decode Binary32 b).
  assert (Hb_fin : exists mb eb,
    db = S754_finite false mb eb /\ 2 ^ 23 <= Zpos mb < 2 ^ 24 /\ -23 <= eb <= 103).
  { unfold db, floating_compute_decode, Bits.binary_float_of_bits_aux, Bits.split_bits.
    change (floating_compute_fraction Binary32) with 23.
    change (floating_compute_exponent Binary32) with 8.
    change (2 ^ 23) with 8388608. change (2 ^ 8) with 256.
    change (8388608 * 256) with (2 ^ 31).
    change (emin (23 + 1) (2 ^ (8 - 1))) with (-149).
    unfold a100_div_fp32_denominator in Hb.
    assert (Hb_sign : (2 ^ 31 <=? b) = false) by (apply Z.leb_gt; lia).
    rewrite Hb_sign.
    set (eb_raw := (b / 8388608) mod 256).
    set (fb := b mod 8388608).
    assert (Hdiv : 127 <= b / 8388608 <= 253)
      by (split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia).
    assert (Heb_eq : eb_raw = b / 8388608) by (unfold eb_raw; apply Z.mod_small; lia).
    assert (Hfb_b : 0 <= fb < 8388608) by (unfold fb; apply Z.mod_pos_bound; lia).
    assert (He0 : (eb_raw =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (He255 : (eb_raw =? 256 - 1) = false) by (apply Z.eqb_neq; lia).
    rewrite He0, He255.
    destruct (fb + 8388608) as [|mb|mb] eqn:Emb; [lia | | lia].
    exists mb, (eb_raw + -149 - 1). repeat split; try lia. }
  destruct Hb_fin as [mb [eb [Hdb [Hmb Heb]]]].
  assert (Ha_cases :
    (exists sa, da = S754_zero sa) \/
    (exists sa ma ea, da = S754_finite sa ma ea /\ Zdigits2 (Zpos ma) + ea <= 127)).
  { unfold da, floating_compute_decode, Bits.binary_float_of_bits_aux, Bits.split_bits.
    change (floating_compute_fraction Binary32) with 23.
    change (floating_compute_exponent Binary32) with 8.
    change (2 ^ 23) with 8388608. change (2 ^ 8) with 256.
    change (8388608 * 256) with (2 ^ 31).
    change (emin (23 + 1) (2 ^ (8 - 1))) with (-149).
    unfold floating_raw_valid in Ha_v; cbn in Ha_v.
    set (am := a mod 2 ^ 31).
    assert (Ha_div : a / 8388608 = (a / 2 ^ 31) * 256 + am / 8388608).
    { pose proof (Z.div_mod a (2 ^ 31) ltac:(lia)) as Hdm.
      fold am in Hdm.
      replace a with (am + (a / 2 ^ 31 * 256) * 8388608) at 1 by lia.
      rewrite Z.div_add by lia. lia. }
    assert (Ham_div : 0 <= am / 8388608 < 254)
      by (split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; unfold am; pose proof (Z.mod_pos_bound a (2^31) ltac:(lia)); lia).
    set (ea_raw := (a / 8388608) mod 256).
    assert (Hea_eq : ea_raw = am / 8388608).
    { unfold ea_raw. rewrite Ha_div.
      replace ((a / 2 ^ 31) * 256 + am / 8388608) with (am / 8388608 + (a / 2 ^ 31) * 256) by ring.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia. reflexivity. }
    set (fa := a mod 8388608).
    assert (Hfa_b : 0 <= fa < 8388608) by (unfold fa; apply Z.mod_pos_bound; lia).
    destruct (ea_raw =? 0) eqn:Ee0.
    - destruct fa as [|ma|ma] eqn:Efa; [left; eexists; reflexivity | | lia].
      right; eexists _, ma, (-149). split; [reflexivity|].
      assert (Hd : Zdigits2 (Zpos ma) <= 23)
        by (apply Zdigits2_le_of_lt_pow2; [lia | lia | change (2^23) with 8388608; lia]).
      lia.
    - assert (He255 : (ea_raw =? 256 - 1) = false) by (apply Z.eqb_neq; lia).
      rewrite He255.
      destruct (fa + 8388608) as [|ma|ma] eqn:Ema; [lia | | lia].
      right; eexists _, ma, (ea_raw + -149 - 1). split; [reflexivity|].
      assert (Hd : Zdigits2 (Zpos ma) <= 24)
        by (apply Zdigits2_le_of_lt_pow2; [lia | lia | change (2^24) with 16777216; lia]).
      lia. }
  rewrite Hdb.
  destruct Ha_cases as [[sa Hda] | [sa [ma [ea [Hda Hmaea]]]]]; rewrite Hda.
  - cbn [floating_compute_divide].
    split; [apply floating_compute_encode_valid|].
    unfold floating_compute_encode, floating_compute_encode_unchecked; cbn.
    destruct sa; vm_compute; reflexivity.
  - cbn [floating_compute_divide].
    change (floating_compute_precision Binary32) with 24.
    change (floating_compute_emax Binary32) with 128.
    change (floating_compute_mode NearestEven) with BinarySingleNaN.mode_NE.
    unfold SFdiv_core_binary.
    set (d1 := Zdigits2 (Zpos ma)).
    set (d2 := Zdigits2 (Zpos mb)).
    assert (Hd2 : d2 = 24).
    { unfold d2. pose proof (Zdigits2_pos_bounds mb) as [Hlo Hhi].
      assert (Hle : Zdigits2 (Zpos mb) <= 24) by (apply Zdigits2_le_of_lt_pow2; lia).
      assert (Hge : 24 <= Zdigits2 (Zpos mb)).
      { destruct (Z.le_gt_cases 24 (Zdigits2 (Zpos mb))) as [|Hgt]; [assumption|].
        assert (Hpow : 2 ^ Zdigits2 (Zpos mb) <= 2 ^ 23) by (apply Z.pow_le_mono_r; lia). lia. }
      lia. }
    set (e' := Z.min (fexp 24 128 (d1 + ea - (d2 + eb))) (ea - eb)).
    assert (He'_le : e' <= 102) by (unfold e', fexp, emin; lia).
    set (s := ea - eb - e').
    assert (Hs_nn : 0 <= s) by (unfold s, e'; lia).
    set (m' := match s with 0 => Zpos ma | Zpos _ => Z.shiftl (Zpos ma) s | Zneg _ => 0 end).
    assert (Hm'_val : m' = Zpos ma * 2 ^ s).
    { unfold m'. destruct s as [|ps|ps]; [ring | apply Z.shiftl_mul_pow2; lia | lia]. }
    destruct (Z.div_eucl m' (Zpos mb)) as [q rem] eqn:Ediv.
    pose proof (Z_div_mod_full m' (Zpos mb) ltac:(lia)) as Hdm.
    rewrite Ediv in Hdm. destruct Hdm as [Hdm_eq [Hrem_b | Hrem_b]]; [| lia].
    assert (Hq_nn : 0 <= q).
    { assert (Hm'_nn : 0 <= m') by (rewrite Hm'_val; apply Z.mul_nonneg_nonneg; [lia | apply Z.pow_nonneg; lia]).
      nia. }
    assert (Hq_digits : Zdigits2 q + e' <= 127).
    { assert (Hq_lt : q < 2 ^ (127 - e')).
      { assert (H1 : Zpos ma < 2 ^ d1) by (apply Zdigits2_pos_bounds).
        assert (H2 : m' < 2 ^ (d1 + s)).
        { rewrite Hm'_val, Z.pow_add_r by (unfold d1; destruct ma; cbn; lia).
          apply Z.mul_lt_mono_pos_r; [apply Z.pow_pos_nonneg; lia | exact H1]. }
        assert (H3 : Zpos mb * q < 2 ^ (d1 + s)) by lia.
        assert (H4 : 2 ^ 23 * q <= Zpos mb * q) by (apply Z.mul_le_mono_nonneg_r; lia).
        assert (H5 : 2 ^ 23 * q < 2 ^ (23 + (127 - e'))).
        { assert (Hexp_le : d1 + s <= 23 + (127 - e')) by (unfold s; lia).
          assert (Hpow : 2 ^ (d1 + s) <= 2 ^ (23 + (127 - e'))) by (apply Z.pow_le_mono_r; lia).
          lia. }
        rewrite Z.pow_add_r in H5 by lia.
        assert (H23p : 0 < 2 ^ 23) by lia. nia. }
      assert (Hdq : Zdigits2 q <= 127 - e') by (apply Zdigits2_le_of_lt_pow2; lia).
      lia. }
    unfold BinarySingleNaN.binary_round_aux.
    pose proof (shr_fexp_bounds q e' (new_location (Zpos mb) rem) Hq_nn ltac:(lia) Hq_digits) as Hs1.
    destruct (shr_fexp 24 128 q e' (new_location (Zpos mb) rem)) as [mrs' e1] eqn:Es1.
    destruct Hs1 as [Hmrs' He1].
    set (m1 := BinarySingleNaN.choice_mode BinarySingleNaN.mode_NE (xorb sa false) (shr_m mrs') (loc_of_shr_record mrs')).
    pose proof (choice_mode_ne_bounds (xorb sa false) (shr_m mrs') (loc_of_shr_record mrs') Hmrs') as Hm1.
    pose proof (shr_fexp_step2_bounds m1 e1 Hm1 He1) as Hs2.
    pose proof (shr_fexp_emin_ge m1 e1 loc_Exact) as Hemin.
    destruct (shr_fexp 24 128 m1 e1 loc_Exact) as [mrs'' e2] eqn:Es2.
    cbn [snd] in Hemin. destruct Hs2 as [Hmrs'' He2].
    destruct (shr_m mrs'') as [|mf|mf] eqn:Emf; [| | lia].
    + split; [apply floating_compute_encode_valid|].
      unfold floating_compute_encode, floating_compute_encode_unchecked; cbn.
      destruct (xorb sa false); vm_compute; reflexivity.
    + unfold BinarySingleNaN.binary_fit_aux.
      assert (Hfit : (e2 <=? 128 - 24) = true) by (apply Z.leb_le; lia).
      rewrite Hfit.
      apply floating_compute_encode_finite_is_finite; lia.
Qed.

Theorem a100_div_fp32_conformance_satisfiable :
  exists dev : Z -> Z -> Z -> Prop,
    (forall a b, a100_div_fp32_numerator a -> a100_div_fp32_denominator b ->
       exists y, dev a b y) /\
    a100_div_fp32_swish_conformance dev.
Proof.
  exists (fun a b y => a100_div_fp32_rounded a b = Some y). split.
  - intros a b Ha Hb.
    destruct (a100_div_fp32_rounded_finite a b Ha Hb) as [r [Hr _]].
    exists r; exact Hr.
  - intros a b y Ha Hb Hr.
    destruct (a100_div_fp32_rounded_finite a b Ha Hb) as [r [Hr' Hfin]].
    assert (Hy : y = r) by congruence. subst y.
    split; [exact Ha | split; [exact Hb | split; [exact Hfin |]]].
    exists r; split; [exact Hr' | split; [exact Hfin | rewrite Z.sub_diag; lia]].
Qed.

Theorem a100_div_fp32_three_step_refutation :
  ~ a100_div_fp32_permitted fp32_hw_one fp32_hw_one (fp32_hw_one + 3).
Proof.
  unfold a100_div_fp32_permitted.
  intros [_ [_ [_ [r [Hr [_ Hstep]]]]]].
  assert (Hval : a100_div_fp32_rounded fp32_hw_one fp32_hw_one = Some 1065353216)
    by (vm_compute; reflexivity).
  rewrite Hval in Hr. inversion Hr; subst r.
  revert Hstep. vm_compute. intro H; exact (H eq_refl).
Qed.

Theorem a100_div_fp32_exact_real_counterexample :
  Z.abs (fp32_hw_signed_units 1266530447 * fp32_hw_units 1911357249 -
         fp32_hw_signed_units 2112545569 * 2 ^ 149) >
  2 * 2 ^ 149 * fp32_hw_units 1911357249.
Proof. vm_compute; reflexivity. Qed.

(** ** 3. Constructive FP32 Unit Quantizer for [sin.approx.f32] & [cos.approx.f32] *)

Definition fp32_quantize_unit_23 (r : Z) : Z :=
  let q := Z.abs r / 2 ^ 126 in
  if q =? 0 then 0
  else
    let k := Z.log2 q in
    let exp := 104 + k in
    let frac := q * 2 ^ (23 - k) - 2 ^ 23 in
    (if r <? 0 then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac.

Lemma fp32_quantize_unit_23_spec : forall r,
  Z.abs r <= ptx_trig_unit_scale ->
  let w := fp32_quantize_unit_23 r in
  floating_raw_valid Binary32 w /\
  ptx_trig_unit_bounded w /\
  Z.abs (fp32_hw_signed_units w - r) < 2 ^ 126.
Proof.
  intros r Hr. unfold fp32_quantize_unit_23, ptx_trig_unit_scale in *.
  set (q := Z.abs r / 2 ^ 126).
  pose proof (Z.div_mod (Z.abs r) (2 ^ 126) ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound (Z.abs r) (2 ^ 126) ltac:(lia)) as Hdmb.
  fold q in Hdm.
  assert (Hq_nn : 0 <= q) by (unfold q; apply Z.div_pos; lia).
  assert (Hq_le : q <= 2 ^ 23).
  { unfold q. apply Z.div_le_upper_bound; [lia|].
    change (2 ^ 126 * 2 ^ 23) with (2 ^ 149). lia. }
  destruct (Z.eqb_spec q 0) as [Hq0 | Hqnz].
  - rewrite Hq0 in Hdm.
    split; [| split; [split |]].
    + unfold floating_raw_valid; cbn; lia.
    + unfold ptx_fp32_finite; cbn; exact I.
    + change (fp32_hw_units 0) with 0. apply Z.pow_nonneg; lia.
    + change (fp32_hw_signed_units 0) with 0. rewrite Z.sub_0_l, Z.abs_opp. lia.
  - set (k := Z.log2 q).
    assert (Hk_lo : 0 <= k) by (unfold k; apply Z.log2_nonneg).
    assert (Hk_hi : k <= 23) by (unfold k; change 23 with (Z.log2 (2 ^ 23)); apply Z.log2_le_mono; exact Hq_le).
    pose proof (Z.log2_spec q ltac:(lia)) as [Hkl Hkh]. fold k in Hkl, Hkh.
    set (exp := 104 + k).
    set (frac := q * 2 ^ (23 - k) - 2 ^ 23).
    assert (Hfrac_b : 0 <= frac < 2 ^ 23).
    { unfold frac.
      assert (Hpow_pos : 0 < 2 ^ (23 - k)) by (apply Z.pow_pos_nonneg; lia).
      assert (Hlo : 2 ^ 23 <= q * 2 ^ (23 - k)).
      { replace (2 ^ 23) with (2 ^ k * 2 ^ (23 - k)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        apply Z.mul_le_mono_nonneg_r; lia. }
      assert (Hhi : q * 2 ^ (23 - k) < 2 ^ 24).
      { replace (2 ^ 24) with (2 ^ (k + 1) * 2 ^ (23 - k)) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
        apply Z.mul_lt_mono_pos_r; lia. }
      change (2 ^ 24) with (2 ^ 23 + 2 ^ 23) in Hhi. lia. }
    pose proof (fp32_pack_unpack_normal (r <? 0) exp frac ltac:(unfold exp; lia) Hfrac_b)
      as [Hv [Hneg [Hcls [_ [_ Hu]]]]].
    set (w := (if r <? 0 then 2 ^ 31 else 0) + exp * 2 ^ 23 + frac) in *.
    assert (Hu_val : fp32_hw_units w = q * 2 ^ 126).
    { rewrite Hu. unfold frac, exp.
      replace (q * 2 ^ (23 - k) - 2 ^ 23 + 2 ^ 23) with (q * 2 ^ (23 - k)) by ring.
      replace (104 + k - 1) with (103 + k) by lia.
      rewrite <- Z.mul_assoc, <- Z.pow_add_r by lia.
      replace (23 - k + (103 + k)) with 126 by lia. reflexivity. }
    split; [| split; [split |]].
    + exact Hv.
    + unfold ptx_fp32_finite. rewrite Hcls. exact I.
    + unfold ptx_trig_unit_scale. rewrite Hu_val.
      replace (2 ^ 149) with (2 ^ 23 * 2 ^ 126) by (rewrite <- Z.pow_add_r by lia; reflexivity).
      apply Z.mul_le_mono_nonneg_r; [apply Z.pow_nonneg; lia | exact Hq_le].
    + unfold fp32_hw_signed_units. rewrite Hneg, Hu_val.
      destruct (Z.ltb_spec r 0); lia.
Qed.

(** ** 4. [sin.approx.f32] Unified A100/H100 Parity, Specials, Totality & Refutations *)

Theorem ptx_sin_approx_arch_parity : forall ref_sin x y,
  ptx_sin_approx_permitted SfuArchA100 ref_sin x y <->
  ptx_sin_approx_permitted SfuArchH100 ref_sin x y.
Proof. intros ref_sin x y; reflexivity. Qed.

Theorem ptx_sin_approx_conformance_parity : forall ref_sin native,
  a100_sin_approx_conformance ref_sin native <->
  h100_sin_approx_conformance ref_sin native.
Proof. intros ref_sin native; reflexivity. Qed.

Theorem ptx_sin_approx_special_values : forall arch ref_sin x y,
  ptx_sin_approx_permitted arch ref_sin x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  ((fp32_hw_class x = FloatingNaN \/ fp32_hw_class x = FloatingInfinity) -> fp32_hw_class y = FloatingNaN) /\
  (fp32_hw_class x = FloatingZero -> y = x) /\
  (fp32_hw_class x = FloatingSubnormal -> y = ptx_trig_signed_zero x) /\
  (fp32_hw_class x = FloatingNormal -> ptx_trig_unit_bounded y).
Proof.
  intros arch ref_sin x y [Vx [Vy Body]].
  split; [exact Vx | split; [exact Vy | split; [| split; [| split]]]].
  - intros [H|H]; rewrite H in Body; exact Body.
  - intro H; rewrite H in Body; exact Body.
  - intro H; rewrite H in Body; exact Body.
  - intro H; rewrite H in Body; exact (proj1 Body).
Qed.

Definition ptx_sin_ref_fn (ref_sin : Z -> Z) (x : Z) : Z :=
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => 0x7fc00000
  | FloatingZero => x
  | FloatingSubnormal => ptx_trig_signed_zero x
  | FloatingNormal => fp32_quantize_unit_23 (ref_sin x)
  end.

Theorem ptx_sin_approx_conformance_satisfiable : forall arch ref_sin,
  (forall x, Z.abs (ref_sin x) <= ptx_trig_unit_scale) ->
  exists dev : Z -> Z -> Prop,
    (forall x, floating_raw_valid Binary32 x -> exists y, dev x y) /\
    ptx_sin_approx_conformance arch ref_sin dev.
Proof.
  intros arch ref_sin Hbd.
  exists (fun x y => y = ptx_sin_ref_fn ref_sin x). split.
  - intros x _. exists (ptx_sin_ref_fn ref_sin x). reflexivity.
  - intros x y Hx ->. unfold ptx_sin_approx_permitted, ptx_sin_ref_fn.
    destruct (fp32_hw_class x) eqn:Ecls.
    + (* FloatingZero *)
      split; [exact Hx | split; [exact Hx | reflexivity]].
    + (* FloatingSubnormal *)
      split; [exact Hx | split; [unfold ptx_trig_signed_zero, floating_raw_valid, fp32_hw_negative_zero; destruct (fp32_hw_negative x); cbn; lia | reflexivity]].
    + (* FloatingNormal *)
      pose proof (fp32_quantize_unit_23_spec (ref_sin x) (Hbd x)) as [Hv [Hub Herr]].
      split; [exact Hx | split; [exact Hv | split; [exact Hub | split]]].
      * intros _. unfold ptx_trig_within_tol, ptx_trig_two_pi_tol_for, ptx_trig_two_pi_tol_units.
        assert (Htol : 2 ^ 126 <= 2 ^ 129) by (apply Z.pow_le_mono_r; lia).
        exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Herr) Htol).
      * intros _. unfold ptx_trig_within_tol, ptx_trig_wide_tol_for, ptx_trig_wide_tol_units.
        assert (Htol : 2 ^ 126 <= 2 ^ 143) by (apply Z.pow_le_mono_r; lia).
        exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Herr) Htol).
    + (* FloatingInfinity *)
      split; [exact Hx | split; [unfold floating_raw_valid; cbn; lia | reflexivity]].
    + (* FloatingNaN *)
      split; [exact Hx | split; [unfold floating_raw_valid; cbn; lia | reflexivity]].
Qed.

Theorem ptx_sin_approx_exact_witnesses :
  let ref := fun x => if x =? 0x3fc90fdb then ptx_trig_unit_scale else 0 in
  ptx_sin_approx_permitted SfuArchA100 ref 0 0 /\
  ptx_sin_approx_permitted SfuArchH100 ref fp32_hw_negative_zero fp32_hw_negative_zero /\
  ptx_sin_approx_permitted SfuArchA100 ref 1 0 /\
  ptx_sin_approx_permitted SfuArchH100 ref (fp32_hw_negative_zero + 1) fp32_hw_negative_zero /\
  ptx_sin_approx_permitted SfuArchH100 ref fp32_hw_positive_infinity 0x7fc00000 /\
  ptx_sin_approx_permitted SfuArchH100 ref 0x3fc90fdb fp32_hw_one.
Proof.
  repeat split; try (vm_compute; congruence); try (intro; vm_compute; discriminate); exact I.
Qed.

Theorem ptx_sin_approx_refutations :
  let ref_one := fun _ => ptx_trig_unit_scale in
  (* (a) wrong sign on negative subnormal *)
  ~ ptx_sin_approx_permitted SfuArchH100 ref_one (fp32_hw_negative_zero + 1) 0 /\
  (* (b) output magnitude > 1.0 (2.0 = 0x40000000) *)
  ~ ptx_sin_approx_permitted SfuArchA100 ref_one 0x3fc90fdb 0x40000000 /\
  (* (c) error > 2^-20 inside [-2*pi, 2*pi]: sin(pi/2) = 1.0 vs 0.5 = 0x3f000000 *)
  ~ ptx_sin_approx_permitted SfuArchH100 ref_one 0x3fc90fdb 0x3f000000.
Proof.
  split; [| split].
  - intros [_ [_ H]]. revert H; vm_compute; discriminate.
  - intros [_ [_ [[_ Hunit] _]]]. revert Hunit; vm_compute; intro H; exact (H eq_refl).
  - intros [_ [_ [_ [H2pi _]]]].
    assert (Hin : ptx_trig_in_two_pi 0x3fc90fdb) by (vm_compute; discriminate).
    specialize (H2pi Hin). revert H2pi; vm_compute; intro H; exact (H eq_refl).
Qed.

(** ** 5. [cos.approx.f32] Unified A100/H100 Parity, Specials, Totality & Refutations *)

Theorem ptx_cos_approx_arch_parity : forall ref_cos x y,
  ptx_cos_approx_permitted SfuArchA100 ref_cos x y <->
  ptx_cos_approx_permitted SfuArchH100 ref_cos x y.
Proof. intros ref_cos x y; reflexivity. Qed.

Theorem ptx_cos_approx_conformance_parity : forall ref_cos native,
  a100_cos_approx_conformance ref_cos native <->
  h100_cos_approx_conformance ref_cos native.
Proof. intros ref_cos native; reflexivity. Qed.

Theorem ptx_cos_approx_special_values : forall arch ref_cos x y,
  ptx_cos_approx_permitted arch ref_cos x y ->
  floating_raw_valid Binary32 x /\ floating_raw_valid Binary32 y /\
  ((fp32_hw_class x = FloatingNaN \/ fp32_hw_class x = FloatingInfinity) -> fp32_hw_class y = FloatingNaN) /\
  ((fp32_hw_class x = FloatingZero \/ fp32_hw_class x = FloatingSubnormal) -> y = fp32_hw_one) /\
  (fp32_hw_class x = FloatingNormal -> ptx_trig_unit_bounded y).
Proof.
  intros arch ref_cos x y [Vx [Vy Body]].
  split; [exact Vx | split; [exact Vy | split; [| split]]].
  - intros [H|H]; rewrite H in Body; exact Body.
  - intros [H|H]; rewrite H in Body; exact Body.
  - intro H; rewrite H in Body; exact (proj1 Body).
Qed.

Definition ptx_cos_ref_fn (ref_cos : Z -> Z) (x : Z) : Z :=
  match fp32_hw_class x with
  | FloatingNaN | FloatingInfinity => 0x7fc00000
  | FloatingZero | FloatingSubnormal => fp32_hw_one
  | FloatingNormal => fp32_quantize_unit_23 (ref_cos x)
  end.

Theorem ptx_cos_approx_conformance_satisfiable : forall arch ref_cos,
  (forall x, Z.abs (ref_cos x) <= ptx_trig_unit_scale) ->
  exists dev : Z -> Z -> Prop,
    (forall x, floating_raw_valid Binary32 x -> exists y, dev x y) /\
    ptx_cos_approx_conformance arch ref_cos dev.
Proof.
  intros arch ref_cos Hbd.
  exists (fun x y => y = ptx_cos_ref_fn ref_cos x). split.
  - intros x _. exists (ptx_cos_ref_fn ref_cos x). reflexivity.
  - intros x y Hx ->. unfold ptx_cos_approx_permitted, ptx_cos_ref_fn.
    destruct (fp32_hw_class x) eqn:Ecls.
    + (* FloatingZero *)
      split; [exact Hx | split; [unfold floating_raw_valid, fp32_hw_one; cbn; lia | reflexivity]].
    + (* FloatingSubnormal *)
      split; [exact Hx | split; [unfold floating_raw_valid, fp32_hw_one; cbn; lia | reflexivity]].
    + (* FloatingNormal *)
      pose proof (fp32_quantize_unit_23_spec (ref_cos x) (Hbd x)) as [Hv [Hub Herr]].
      split; [exact Hx | split; [exact Hv | split; [exact Hub | split]]].
      * intros _. unfold ptx_trig_within_tol, ptx_trig_two_pi_tol_for, ptx_trig_two_pi_tol_units.
        assert (Htol : 2 ^ 126 <= 2 ^ 129) by (apply Z.pow_le_mono_r; lia).
        exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Herr) Htol).
      * intros _. unfold ptx_trig_within_tol, ptx_trig_wide_tol_for, ptx_trig_wide_tol_units.
        assert (Htol : 2 ^ 126 <= 2 ^ 143) by (apply Z.pow_le_mono_r; lia).
        exact (Z.le_trans _ _ _ (Z.lt_le_incl _ _ Herr) Htol).
    + (* FloatingInfinity *)
      split; [exact Hx | split; [unfold floating_raw_valid; cbn; lia | reflexivity]].
    + (* FloatingNaN *)
      split; [exact Hx | split; [unfold floating_raw_valid; cbn; lia | reflexivity]].
Qed.

Theorem ptx_cos_approx_exact_witnesses :
  let ref := fun x => if x =? 0x40490fdb then -ptx_trig_unit_scale else 0 in
  ptx_cos_approx_permitted SfuArchA100 ref 0 fp32_hw_one /\
  ptx_cos_approx_permitted SfuArchH100 ref fp32_hw_negative_zero fp32_hw_one /\
  ptx_cos_approx_permitted SfuArchA100 ref 1 fp32_hw_one /\
  ptx_cos_approx_permitted SfuArchH100 ref (fp32_hw_negative_zero + 1) fp32_hw_one /\
  ptx_cos_approx_permitted SfuArchH100 ref fp32_hw_negative_infinity 0x7fc00000 /\
  ptx_cos_approx_permitted SfuArchH100 ref 0x40490fdb 0xbf800000.
Proof.
  repeat split; try (vm_compute; congruence); try (intro; vm_compute; discriminate); exact I.
Qed.

Theorem ptx_cos_approx_refutations :
  let ref_zero := fun _ => 0 in
  (* (a) cos(+0) must be +1.0, not 0.0 *)
  ~ ptx_cos_approx_permitted SfuArchH100 ref_zero 0 0 /\
  (* (b) cos(subnormal) must be +1.0, not 0.0 *)
  ~ ptx_cos_approx_permitted SfuArchA100 ref_zero 1 0 /\
  (* (c) error > 2^-6 inside [-2^16, 2^16]: ref = 0 vs 0.5 = 0x3f000000 *)
  ~ ptx_cos_approx_permitted SfuArchH100 ref_zero 0x47800000 0x3f000000.
Proof.
  split; [| split].
  - intros [_ [_ H]]. revert H; vm_compute; discriminate.
  - intros [_ [_ H]]. revert H; vm_compute; discriminate.
  - intros [_ [_ [_ [_ Hwide]]]].
    assert (Hin : ptx_trig_in_wide 0x47800000) by (vm_compute; discriminate).
    specialize (Hwide Hin). revert Hwide; vm_compute; intro H; exact (H eq_refl).
Qed.
