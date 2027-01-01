(** * End-to-End PR 1 Atomic Tile Semantics, Hardening & Refinement Regressions

    Executable ([vm_compute]) and symbolic regression tests exercising:
    1. Real IEEE-754 binary32 hardware law proofs ([nki_hw_laws_exact_ieee],
       [mosaic_hw_laws_exact_ieee] on [tile_hw_exact_ieee]) AND bounded
       hardware law witnesses ([nki_hw_laws_bounded_inhabited],
       [mosaic_hw_laws_bounded_inhabited]),
    2. End-to-end [allocate_tile_program] + [compile_tile_program_to_artifact]
       on Trainium NKI (elementwise exact, GEMM K-loop with [TamOnLoopIv],
       non-unit-step GEMM K-loop with [TamOnLoopIv] normalization (L-1b),
       NCv3 [LNC=2] + [TsCoreBarrier], normalized non-unit-step loop) and
       Google TPU Mosaic (elementwise exact, GEMM K-loop on v5e & v6e),
    3. End-to-end symbolic refinement witnesses instantiating
       [compile_tile_program_to_artifact_sound] directly on REAL
       [tile_hw_exact_ieee] for both NKI and TPU Mosaic,
    4. All hardened negative controls with matching positive controls:
       - H-1: nested [NsFor] IV shadowing rejected (and distinct inner IV accepted),
       - H-2: real [tile_hw_exact_ieee] laws & exact-policy scalar/op gates,
       - H-3: duplicate buffer [var] names & HBM param/arg collisions rejected on NKI & Mosaic,
       - H1: binary32 scalar exactness, 12-dec Mosaic ratio exactness,
             [TileUnarySqrt] / [NkiActSqrt] / [MunSqrt], narrowing casts,
       - H2: path-sound [NsIfGuard], [NsFor], [NsMatmulLoopStep], [MsFor]
             lifecycle and DMA/VMEM invariance checks,
       - H6: [cta_lnc_cores] propagation & NCv2 rejection of LNC=2,
       - M-1: negative [MsFor] / [TsFor] start rejected on TPU Mosaic & [MaccGtZero] semantics,
       - M1: fail-closed [TsLet] rejection on TPU Mosaic,
       - M2: [TsBroadcastRow] [p = 128] + unsliced [TbrTile] enforcement on NKI,
       - M-4: 1D Mosaic DMA ([cols = 0]) copies column 0 instead of no-op,
       - M-5: inexact [MsVpuScalar] literals rejected by [mosaic_policy_okb TilePolicyExact],
       - M-6: unzeroed TPU MXU operand rejected by [allocate_tile_program] & [emit_verified_mosaic_kernel],
       - L-1 / L-1b: loop normalization positive-step, [iv_i] freshness,
             body-invariance, and [TamOnLoopIv iv -> iv_i] rewrite on NKI,
       - L2: Python 3 keyword rejection in NKI identifiers and [NsIfGuard]
             branch dtype merging in [nki_stmt_matmul_kinds],
       - Target isolation: CUDA [a100_default_target] / [h100_default_target]
         rejected everywhere.

    Zero axioms. Zero [Admitted]. Zero [Reals]. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith ZArith.Znumtheory
  Bool.Bool Arith.PeanoNat Lia.
From Flocq.IEEE754 Require Import Bits BinarySingleNaN.
From Kcert.Spec.ir Require Import FloatingBits FloatingMode FloatingCompute.
From Kcert.Spec.target Require Import
  Baseline TrnScratchpad TrnTileLifecycle Trn2Extensions TpuScratchpad TpuDmaLifecycle.
From Kcert.Spec.profiles.a100_v0 Require Import Baseline.
From Kcert.Spec.profiles.h100_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn1_v0 Require Import Baseline.
From Kcert.Spec.profiles.trn2_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v5e_v0 Require Import Baseline.
From Kcert.Spec.profiles.tpu_v6e_v0 Require Import Baseline.
From Kcert.Analyses.tile Require Import
  ScratchpadTileIR TileSchedulePasses TileScratchpadAlloc
  TileKernelIR AtomicTileSemantics TileProgramAlloc TileTargetPasses.
From Kcert.Emit Require Import
  NormalizedPrinter NkiAtomicPrinter MosaicAtomicPrinter AtomicBackendSemantics TileBackendCodegen.
Import ListNotations.
Open Scope string_scope.
Open Scope list_scope.

(** ** 1. Real IEEE-754 Binary32 Hardware Law Proofs ([tile_hw_exact_ieee], Fix H-2) *)

Section ExactIeeeHardwareLaws.
  Open Scope Z_scope.

  Local Lemma testbit_lt_pow2_31 : forall y,
    0 <= y < 2^31 -> Z.testbit y 31 = false.
  Proof.
    intros y Hy.
    destruct (Z.eq_dec y 0) as [->|Hnz]; [apply Z.bits_0|].
    apply Z.bits_above_log2; [lia|].
    apply Z.log2_lt_pow2; lia.
  Qed.

  Local Lemma z_lxor_bit31 : forall x : Z,
    0 <= x < 4294967296 ->
    Z.lxor x (Z.shiftl 1 31) =
    if (2147483648 <=? x) then x - 2147483648 else x + 2147483648.
  Proof.
    intros x Hx.
    assert (Hpow : Z.shiftl 1 31 = 2^31) by reflexivity.
    assert (Hadd_xor : forall y, 0 <= y < 2^31 -> Z.lxor y (2^31) = y + 2^31).
    { intros y Hy. symmetry. apply Z.add_nocarry_lxor.
      apply Z.bits_inj. intro k.
      destruct (Z_lt_dec k 0) as [Hk|Hk].
      - rewrite !Z.testbit_neg_r by lia. reflexivity.
      - rewrite Z.land_spec, Z.bits_0.
        destruct (Z.eq_dec k 31) as [->|Hne].
        + rewrite testbit_lt_pow2_31 by exact Hy. reflexivity.
        + rewrite Z.pow2_bits_false by lia. apply Bool.andb_false_r. }
    rewrite Hpow.
    destruct (2147483648 <=? x) eqn:Hge.
    - apply Z.leb_le in Hge.
      set (y := x - 2147483648).
      assert (Hy : 0 <= y < 2^31) by (subst y; change (2^31) with 2147483648; lia).
      replace x with (y + 2^31) by (subst y; change (2^31) with 2147483648; lia).
      rewrite <- Hadd_xor by exact Hy.
      rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
    - apply Z.leb_gt in Hge.
      apply Hadd_xor. change (2^31) with 2147483648; lia.
  Qed.

  Local Lemma join_split_flip_bit31 : forall x : Z,
    0 <= x < 4294967296 ->
    let '(s, m, e) := split_bits 23 8 x in
    join_bits 23 8 (negb s) m e mod 4294967296 = Z.lxor x (Z.shiftl 1 31).
  Proof.
    intros x Hx.
    unfold split_bits, join_bits.
    change (2^23) with 8388608. change (2^8) with 256. change (8388608 * 256) with 2147483648.
    rewrite z_lxor_bit31 by exact Hx.
    assert (Hdm1 : x = 8388608 * (x / 8388608) + x mod 8388608) by (apply Z.div_mod; lia).
    assert (Hm : 0 <= x mod 8388608 < 8388608) by (apply Z.mod_pos_bound; lia).
    assert (Hq : 0 <= x / 8388608 < 512).
    { split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]. }
    assert (Hdm2 : x / 8388608 = 256 * ((x / 8388608) / 256) + (x / 8388608) mod 256)
      by (apply Z.div_mod; lia).
    assert (He : 0 <= (x / 8388608) mod 256 < 256) by (apply Z.mod_pos_bound; lia).
    rewrite Z.shiftl_mul_pow2 by lia. change (2^23) with 8388608.
    destruct (2147483648 <=? x) eqn:Hge; cbn [negb].
    - apply Z.leb_le in Hge.
      assert (Hq1 : 256 <= x / 8388608) by (apply Z.div_le_lower_bound; lia).
      assert (Hqq : (x / 8388608) / 256 = 1).
      { assert (H1 : 1 <= (x / 8388608) / 256) by (apply Z.div_le_lower_bound; lia).
        assert (H2 : (x / 8388608) / 256 < 2) by (apply Z.div_lt_upper_bound; lia).
        lia. }
      assert (Hval : (0 + (x / 8388608) mod 256) * 8388608 + x mod 8388608 = x - 2147483648) by lia.
      rewrite Hval, Z.mod_small; lia.
    - apply Z.leb_gt in Hge.
      assert (Hq0 : x / 8388608 < 256) by (apply Z.div_lt_upper_bound; lia).
      assert (Hqq : (x / 8388608) / 256 = 0) by (apply Z.div_small; lia).
      assert (Hval : (256 + (x / 8388608) mod 256) * 8388608 + x mod 8388608 = x + 2147483648) by lia.
      rewrite Hval, Z.mod_small; lia.
  Qed.

  Local Lemma iter_pos_shr1_23 : forall p : positive,
    SpecFloat.iter_pos SpecFloat.shr_1 23%positive
      (SpecFloat.shr_record_of_loc (Z.pos (p * 8388608)) SpecFloat.loc_Exact) =
    {| SpecFloat.shr_m := Z.pos p; SpecFloat.shr_r := false; SpecFloat.shr_s := false |}.
  Proof.
    intro p. rewrite Pos.mul_comm. vm_compute. reflexivity.
  Qed.

  Local Lemma zdigits2_pos_mul_pow2_23 : forall p : positive,
    SpecFloat.Zdigits2 (Z.pos (p * 8388608)) = SpecFloat.Zdigits2 (Z.pos p) + 23.
  Proof.
    intro p. rewrite Pos.mul_comm.
    cbn [Pos.mul SpecFloat.Zdigits2].
    assert (Hsucc : forall q, SpecFloat.digits2_pos q~0 = Pos.succ (SpecFloat.digits2_pos q))
      by reflexivity.
    repeat rewrite Hsucc. lia.
  Qed.

  Local Lemma zdigits2_pos_lt_pow2 : forall p : positive, forall k : Z,
    0 < k -> Z.pos p < 2^k -> SpecFloat.Zdigits2 (Z.pos p) <= k.
  Proof.
    induction p; intros k Hk Hlt; cbn [SpecFloat.Zdigits2 SpecFloat.digits2_pos] in *.
    - destruct (Z_le_gt_dec k 1) as [Hle|Hgt].
      + assert (k = 1) by lia. subst. change (2^1) with 2 in Hlt. lia.
      + assert (Hk1 : 0 < k - 1) by lia.
        assert (Hpow : 2^k = 2 * 2^(k - 1)).
        { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
        rewrite Hpow in Hlt.
        assert (Hp : Z.pos p < 2^(k - 1)) by lia.
        specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
    - destruct (Z_le_gt_dec k 1) as [Hle|Hgt].
      + assert (k = 1) by lia. subst. change (2^1) with 2 in Hlt. lia.
      + assert (Hk1 : 0 < k - 1) by lia.
        assert (Hpow : 2^k = 2 * 2^(k - 1)).
        { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
        rewrite Hpow in Hlt.
        assert (Hp : Z.pos p < 2^(k - 1)) by lia.
        specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
    - lia.
  Qed.

  Local Lemma zdigits2_pos_ge_pow2 : forall p : positive, forall k : Z,
    0 <= k -> 2^k <= Z.pos p -> k + 1 <= SpecFloat.Zdigits2 (Z.pos p).
  Proof.
    induction p; intros k Hk Hge; cbn [SpecFloat.Zdigits2 SpecFloat.digits2_pos] in *.
    - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
      assert (Hk1 : 0 <= k - 1) by lia.
      assert (Hpow : 2^k = 2 * 2^(k - 1)).
      { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
      rewrite Hpow in Hge.
      assert (Hp : 2^(k - 1) <= Z.pos p) by lia.
      specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
    - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
      assert (Hk1 : 0 <= k - 1) by lia.
      assert (Hpow : 2^k = 2 * 2^(k - 1)).
      { replace k with ((k - 1) + 1) at 1 by lia. rewrite Z.pow_add_r by lia. change (2^1) with 2. lia. }
      rewrite Hpow in Hge.
      assert (Hp : 2^(k - 1) <= Z.pos p) by lia.
      specialize (IHp (k - 1) Hk1 Hp). cbn [SpecFloat.Zdigits2] in IHp. lia.
    - destruct (Z.eq_dec k 0) as [->|Hne]; [lia|].
      assert (H2 : 2 <= 2^k).
      { replace k with (1 + (k - 1)) by lia. rewrite Z.pow_add_r by lia.
        pose proof (Z.pow_pos_nonneg 2 (k - 1) ltac:(lia) ltac:(lia)).
        change (2^1) with 2. lia. }
      lia.
  Qed.

  Local Lemma binary_round_aux_mul_neg_one : forall sx mp ex,
    ((Z.pos mp < 8388608 /\ ex = -149) \/
     (8388608 <= Z.pos mp < 16777216 /\ -149 <= ex <= 104)) ->
    binary_round_aux 24 128 mode_NE (xorb sx true) (Z.pos (mp * 8388608)) (ex + -23) SpecFloat.loc_Exact =
    SpecFloat.S754_finite (negb sx) mp ex.
  Proof.
    intros sx mp ex Hrng.
    rewrite Bool.xorb_true_r.
    unfold binary_round_aux, SpecFloat.shr_fexp, SpecFloat.fexp, SpecFloat.emin.
    rewrite zdigits2_pos_mul_pow2_23.
    assert (Hdz_eq : Z.max (SpecFloat.Zdigits2 (Z.pos mp) + 23 + (ex + -23) - 24) (3 - 128 - 24) = ex).
    { destruct Hrng as [[Hlt Hex] | [Hnorm Hex]].
      - subst ex.
        assert (Hdz : SpecFloat.Zdigits2 (Z.pos mp) <= 23)
          by (apply zdigits2_pos_lt_pow2; [lia | change (2^23) with 8388608; lia]).
        lia.
      - assert (Hdz1 : 24 <= SpecFloat.Zdigits2 (Z.pos mp))
          by (pose proof (zdigits2_pos_ge_pow2 mp 23 ltac:(lia) ltac:(change (2^23) with 8388608; lia)); lia).
        assert (Hdz2 : SpecFloat.Zdigits2 (Z.pos mp) <= 24)
          by (apply zdigits2_pos_lt_pow2; [lia | change (2^24) with 16777216; lia]).
        lia. }
    rewrite Hdz_eq.
    replace (ex - (ex + -23)) with 23 by lia.
    unfold SpecFloat.shr at 1.
    rewrite iter_pos_shr1_23.
    replace (ex + -23 + 23) with ex by lia.
    cbn [SpecFloat.shr_m SpecFloat.loc_of_shr_record].
    change (choice_mode mode_NE (negb sx) (Z.pos mp) SpecFloat.loc_Exact) with (Z.pos mp).
    assert (Hdz2_eq : Z.max (SpecFloat.Zdigits2 (Z.pos mp) + ex - 24) (3 - 128 - 24) = ex) by lia.
    rewrite Hdz2_eq.
    replace (ex - ex) with 0 by lia.
    cbn [SpecFloat.shr SpecFloat.shr_record_of_loc SpecFloat.shr_m].
    unfold binary_fit_aux.
    destruct (ex <=? 128 - 24) eqn:Hle; [reflexivity|].
    apply Z.leb_gt in Hle. lia.
  Qed.

  Theorem fp32_mul_neg_one_eq_neg : forall neg1 x,
    fp32_exact_eval_int (-1) = Some neg1 ->
    fp32_non_nanb x = true ->
    floating_compute_binary Binary32 NearestEven ComputeMultiply x neg1 =
    (if floating_raw_validb Binary32 x then Some (Z.lxor x (Z.shiftl 1 31)) else None).
  Proof.
    intros neg1 x Hneg1 Hnn.
    change (fp32_exact_eval_int (-1)) with (Some 3212836864) in Hneg1.
    injection Hneg1 as <-.
    unfold floating_compute_binary.
    destruct (floating_raw_validb Binary32 x) eqn:Hval; [|reflexivity].
    change (floating_raw_validb Binary32 3212836864) with true. cbn [andb].
    f_equal.
    assert (Hx : 0 <= x < 4294967296).
    { unfold floating_raw_validb in Hval. cbn in Hval.
      apply Bool.andb_true_iff in Hval as [H0 H1].
      apply Z.leb_le in H0. apply Z.ltb_lt in H1. lia. }
    pose proof (join_split_flip_bit31 x Hx) as Hflip.
    change (floating_compute_decode Binary32 3212836864) with (SpecFloat.S754_finite true 8388608 (-23)).
    unfold fp32_non_nanb in Hnn.
    unfold floating_compute_decode in Hnn |- *.
    change (floating_compute_fraction Binary32) with 23 in Hnn |- *.
    change (floating_compute_exponent Binary32) with 8 in Hnn |- *.
    unfold binary_float_of_bits_aux in Hnn |- *.
    destruct (split_bits 23 8 x) as [[s m] e] eqn:Hsp.
    assert (Hm_rng : 0 <= m < 8388608 /\ 0 <= e < 256).
    { unfold split_bits in Hsp. change (2^23) with 8388608 in Hsp. change (2^8) with 256 in Hsp.
      injection Hsp as _ <- <-. split; apply Z.mod_pos_bound; lia. }
    destruct Hm_rng as [Hm He].
    cbv zeta in Hnn |- *.
    destruct (e =? 0) eqn:He0.
    - apply Z.eqb_eq in He0. subst e.
      destruct m as [|mp|mp]; [| |lia].
      + cbn [Binary.FF2SF floating_compute_multiply].
        unfold floating_compute_encode, floating_compute_encode_unchecked.
        change (floating_compute_fraction Binary32) with 23.
        change (floating_compute_exponent Binary32) with 8.
        change (floating_capacity Binary32) with 4294967296.
        rewrite Bool.xorb_true_r. exact Hflip.
      + cbn [Binary.FF2SF floating_compute_multiply floating_compute_mode].
        change (floating_compute_precision Binary32) with 24.
        change (floating_compute_emax Binary32) with 128.
        change (SpecFloat.emin (23 + 1) (2 ^ (8 - 1))) with (-149).
        rewrite binary_round_aux_mul_neg_one by (left; split; lia).
        unfold floating_compute_encode, floating_compute_encode_unchecked.
        change (floating_compute_fraction Binary32) with 23.
        change (floating_compute_exponent Binary32) with 8.
        change (floating_capacity Binary32) with 4294967296.
        change (floating_compute_emin Binary32) with (-149).
        change (2 ^ 23) with 8388608.
        destruct (0 <=? Z.pos mp - 8388608) eqn:Hsub; [apply Z.leb_le in Hsub; lia|].
        exact Hflip.
    - apply Z.eqb_neq in He0.
      change (2^8 - 1) with 255 in *.
      destruct (e =? 255) eqn:He255.
      + apply Z.eqb_eq in He255. subst e.
        destruct m as [|mp|mp]; [|cbn in Hnn; discriminate|lia].
        cbn [Binary.FF2SF floating_compute_multiply].
        unfold floating_compute_encode, floating_compute_encode_unchecked.
        change (floating_compute_fraction Binary32) with 23.
        change (floating_compute_exponent Binary32) with 8.
        change (floating_capacity Binary32) with 4294967296.
        change (2 ^ 8 - 1) with 255.
        rewrite Bool.xorb_true_r. exact Hflip.
      + apply Z.eqb_neq in He255.
        change (2^23) with 8388608 in *.
        destruct (m + 8388608) as [|mp|mp] eqn:Hmp; [lia| |lia].
        cbn [Binary.FF2SF floating_compute_multiply floating_compute_mode].
        change (floating_compute_precision Binary32) with 24.
        change (floating_compute_emax Binary32) with 128.
        change (SpecFloat.emin (23 + 1) (2 ^ (8 - 1))) with (-149).
        rewrite binary_round_aux_mul_neg_one by (right; split; lia).
        unfold floating_compute_encode, floating_compute_encode_unchecked.
        change (floating_compute_fraction Binary32) with 23.
        change (floating_compute_exponent Binary32) with 8.
        change (floating_capacity Binary32) with 4294967296.
        change (floating_compute_emin Binary32) with (-149).
        change (2 ^ 23) with 8388608.
        destruct (0 <=? Z.pos mp - 8388608) eqn:Hnorm; [|apply Z.leb_gt in Hnorm; lia].
        replace (Z.pos mp - 8388608) with m by lia.
        replace (e + -149 - 1 - -149 + 1) with e by lia.
        exact Hflip.
  Qed.

  Local Lemma reduced_ratio_unique : forall a b c d : Z,
    b <> 0 -> d <> 0 -> a * d = c * b ->
    let ga := Z.gcd a b in
    let na0 := a / ga in let da0 := b / ga in
    let '(na, da) := if (da0 <? 0) then (- na0, - da0) else (na0, da0) in
    let gc := Z.gcd c d in
    let nc0 := c / gc in let dc0 := d / gc in
    let '(nc, dc) := if (dc0 <? 0) then (- nc0, - dc0) else (nc0, dc0) in
    na = nc /\ da = dc.
  Proof.
    intros a b c d Hb Hd Heq. cbv zeta.
    set (ga := Z.gcd a b). set (na0 := a / ga). set (da0 := b / ga).
    set (gc := Z.gcd c d). set (nc0 := c / gc). set (dc0 := d / gc).
    assert (Hga_pos : 0 < ga).
    { pose proof (Z.gcd_nonneg a b).
      destruct (Z.eq_dec ga 0) as [Hz|Hnz]; [|lia].
      apply Z.gcd_eq_0_r in Hz. contradiction. }
    assert (Hgc_pos : 0 < gc).
    { pose proof (Z.gcd_nonneg c d).
      destruct (Z.eq_dec gc 0) as [Hz|Hnz]; [|lia].
      apply Z.gcd_eq_0_r in Hz. contradiction. }
    assert (Ha_div : a = ga * na0).
    { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_l. }
    assert (Hb_div : b = ga * da0).
    { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_r. }
    assert (Hc_div : c = gc * nc0).
    { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_l. }
    assert (Hd_div : d = gc * dc0).
    { apply Z.div_exact; [lia|]. apply Z.mod_divide; [lia|]. apply Z.gcd_divide_r. }
    assert (Hgcd_a : Z.gcd na0 da0 = 1) by (apply (Z.gcd_div_gcd a b ga); [lia | reflexivity]).
    assert (Hgcd_c : Z.gcd nc0 dc0 = 1) by (apply (Z.gcd_div_gcd c d gc); [lia | reflexivity]).
    set (na := if da0 <? 0 then - na0 else na0).
    set (da := if da0 <? 0 then - da0 else da0).
    set (nc := if dc0 <? 0 then - nc0 else nc0).
    set (dc := if dc0 <? 0 then - dc0 else dc0).
    assert (Hpair_a : (if da0 <? 0 then (- na0, - da0) else (na0, da0)) = (na, da))
      by (subst na da; destruct (da0 <? 0); reflexivity).
    assert (Hpair_c : (if dc0 <? 0 then (- nc0, - dc0) else (nc0, dc0)) = (nc, dc))
      by (subst nc dc; destruct (dc0 <? 0); reflexivity).
    rewrite Hpair_a, Hpair_c.
    assert (Hda_pos : 0 < da).
    { subst da. destruct (da0 <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia | apply Z.ltb_ge in Hlt; nia]. }
    assert (Hdc_pos : 0 < dc).
    { subst dc. destruct (dc0 <? 0) eqn:Hlt; [apply Z.ltb_lt in Hlt; lia | apply Z.ltb_ge in Hlt; nia]. }
    assert (Hga1 : Z.gcd na da = 1).
    { subst na da. destruct (da0 <? 0); [rewrite Z.gcd_opp_l, Z.gcd_opp_r | ]; exact Hgcd_a. }
    assert (Hgc1 : Z.gcd nc dc = 1).
    { subst nc dc. destruct (dc0 <? 0); [rewrite Z.gcd_opp_l, Z.gcd_opp_r | ]; exact Hgcd_c. }
    assert (Hcross_a : na * b = a * da) by (subst na da; destruct (da0 <? 0); nia).
    assert (Hcross_c : nc * d = c * dc) by (subst nc dc; destruct (dc0 <? 0); nia).
    assert (Hbd : na * dc * (b * d) = nc * da * (b * d)).
    { transitivity ((na * b) * (dc * d)); [ring|].
      rewrite Hcross_a.
      transitivity ((a * d) * (da * dc)); [ring|].
      rewrite Heq.
      transitivity ((c * dc) * (da * b)); [ring|].
      rewrite <- Hcross_c. ring. }
    assert (Hcross : na * dc = nc * da).
    { apply (Z.mul_reg_r _ _ (b * d)); [intro H0; apply Z.mul_eq_0 in H0 as [|]; contradiction | exact Hbd]. }
    assert (Hdiv1 : (da | dc)).
    { apply (Z.gauss da na dc); [exists nc; lia | rewrite Z.gcd_comm; exact Hga1]. }
    assert (Hdiv2 : (dc | da)).
    { apply (Z.gauss dc nc da); [exists na; lia | rewrite Z.gcd_comm; exact Hgc1]. }
    apply Z.divide_antisym in Hdiv1; [|exact Hdiv2].
    assert (Hda_eq : da = dc) by lia.
    split; [nia | exact Hda_eq].
  Qed.

  Local Lemma fp32_exact_eval_ratio_scale_eq : forall a b c d : Z,
    b <> 0 -> d <> 0 -> a * d = c * b ->
    fp32_exact_eval_ratio a b = fp32_exact_eval_ratio c d.
  Proof.
    intros a b c d Hb Hd Heq.
    pose proof (reduced_ratio_unique a b c d Hb Hd Heq) as Hred.
    unfold fp32_exact_eval_ratio, ratio_fp32_exactb.
    destruct (Z.eqb_spec b 0); [contradiction|].
    destruct (Z.eqb_spec d 0); [contradiction|].
    cbv zeta in Hred |- *.
    set (na0 := a / Z.gcd a b) in *. set (da0 := b / Z.gcd a b) in *.
    set (nc0 := c / Z.gcd c d) in *. set (dc0 := d / Z.gcd c d) in *.
    destruct (if da0 <? 0 then (- na0, - da0) else (na0, da0)) as [na da] eqn:Ea.
    destruct (if dc0 <? 0 then (- nc0, - dc0) else (nc0, dc0)) as [nc dc] eqn:Ec.
    destruct Hred as [Hna Hda].
    assert (Habs_n : Z.abs na0 = Z.abs nc0).
    { destruct (da0 <? 0), (dc0 <? 0); injection Ea as <- <-; injection Ec as <- <-; lia. }
    assert (Habs_d : Z.abs da0 = Z.abs dc0).
    { destruct (da0 <? 0), (dc0 <? 0); injection Ea as <- <-; injection Ec as <- <-; lia. }
    rewrite Habs_n, Habs_d, Hna, Hda. reflexivity.
  Qed.

  Theorem fp32_exact_eval_ratio_12_dec : forall num den : Z,
    ratio_exact_12_decb num den = true ->
    ratio_fp32_exactb num den = true ->
    eval_mosaic_float tile_hw_exact_ieee (ratio_to_mosaic_float num den) =
    fp32_exact_eval_ratio num den.
  Proof.
    intros num den H12 Hfp.
    unfold ratio_exact_12_decb in H12.
    apply Bool.andb_true_iff in H12 as [_ Hmod].
    apply Z.eqb_eq in Hmod.
    assert (Hden : den <> 0).
    { unfold ratio_fp32_exactb in Hfp. destruct (Z.eqb_spec den 0); [discriminate | exact n]. }
    set (S := 1000000000000) in *.
    assert (Haden : 0 < Z.abs den) by lia.
    set (q := (Z.abs num * S) / Z.abs den).
    assert (Hq_exact : Z.abs num * S = Z.abs den * q) by (apply Z.div_exact; [lia | exact Hmod]).
    assert (Hmag : (Z.abs num * S + Z.abs den / 2) / Z.abs den = q).
    { rewrite Hq_exact, Z.mul_comm, Z.div_add_l by lia.
      assert (Hhalf : 0 <= Z.abs den / 2 < Z.abs den)
        by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
      rewrite Z.div_small by exact Hhalf. lia. }
    unfold ratio_to_mosaic_float. fold S. rewrite Hmag.
    cbn [eval_mosaic_float thw_eval_ratio tile_hw_exact_ieee].
    change (Z.pow 10 (- -12)) with S.
    apply fp32_exact_eval_ratio_scale_eq; [subst S; lia | exact Hden|].
    destruct (num <? 0) eqn:Hnl, (den <? 0) eqn:Hdl; cbn [xorb];
      try apply Z.ltb_lt in Hnl; try apply Z.ltb_ge in Hnl;
      try apply Z.ltb_lt in Hdl; try apply Z.ltb_ge in Hdl;
      nia.
  Qed.
End ExactIeeeHardwareLaws.

(** Non-vacuousness on the REAL IEEE-754 binary32 hardware model ([tile_hw_exact_ieee]). *)
Theorem nki_hw_laws_exact_ieee : nki_hw_laws TilePolicyExact tile_hw_exact_ieee.
Proof.
  constructor.
  - exact tile_hw_exact_ieee_extensional.
  - exact fp32_exact_eval_int_zero.
  - exact fp32_exact_eval_sci_zero.
  - intros sc x. reflexivity.
  - intro H. discriminate.
  - intro x. reflexivity.
  - intros neg1 x Hneg1 Hnn. exact (fp32_mul_neg_one_eq_neg neg1 x Hneg1 Hnn).
  - intro x. reflexivity.
  - intro x. reflexivity.
Qed.

Theorem mosaic_hw_laws_exact_ieee : mosaic_hw_laws TilePolicyExact tile_hw_exact_ieee.
Proof.
  constructor.
  - exact tile_hw_exact_ieee_extensional.
  - intros be dt rows cols g Hbe _. rewrite (Hbe eq_refl). reflexivity.
  - exact fp32_exact_eval_ratio_12_dec.
  - intro H. discriminate.
  - intro H. discriminate.
  - intro H. discriminate.
  - intro x. reflexivity.
  - intro x. reflexivity.
  - exact tile_bcast_row_exact_spec.
Qed.

(** ** 2. Inhabited Bounded Hardware Law Witnesses ([witness_hw_ops]) *)

Definition exact_int_bin_op (op : tile_bin_op) (x y : Z) : option Z :=
  match op with
  | TileBinAdd => Some (x + y)%Z
  | TileBinSub => Some (x - y)%Z
  | TileBinMul => Some (x * y)%Z
  | TileBinDiv => if Z.eqb y 0%Z then None else Some (Z.div x y)
  | TileBinMax => Some (Z.max x y)
  | TileBinMin => Some (Z.min x y)
  end.

Definition exact_int_uop (uop : tile_exact_uop) (x : Z) : option Z :=
  match uop with
  | TileUnaryNeg => Some (-x)%Z
  | TileUnaryAbs => Some (Z.abs x)
  | TileUnarySqrt => Some (Z.sqrt x)
  | TileUnarySquare => Some (x * x)%Z
  | TileUnaryCopy => Some x
  | TileUnaryCast _ => Some x
  end.

Definition exact_int_lut_core (lop : tile_lut_op) (x : Z) : option Z :=
  match lop with
  | TileLutExp | TileLutTanh | TileLutSilu | TileLutRsqrt | TileLutRecip => Some x
  end.

Definition exact_int_lut_op (lop : tile_lut_op) (sc : option Z) (x : Z) : option Z :=
  match sc with
  | None => exact_int_lut_core lop x
  | Some s => exact_int_lut_core lop (x * s)%Z
  end.

Definition exact_int_act_op (act : tile_act_kind) (sc _bias : option Z) (x : Z) : option Z :=
  match act with
  | TactExp => exact_int_lut_op TileLutExp sc x
  | TactTanh => exact_int_lut_op TileLutTanh sc x
  | TactSilu => exact_int_lut_op TileLutSilu sc x
  | TactRsqrt => exact_int_lut_op TileLutRsqrt sc x
  | TactRecip => exact_int_lut_op TileLutRecip sc x
  | TactSqrt => Some (Z.sqrt x)
  | TactSquare => Some (x * x)%Z
  | TactCopy => match sc with Some s => Some (x * s)%Z | None => Some x end
  end.

Definition exact_int_eval_sci (m e : Z) : option Z :=
  if (0 <=? e)%Z then Some (m * Z.pow 10 e)%Z else Some 0%Z.

Definition exact_int_eval_ratio (_n d : Z) : option Z :=
  if Z.eqb d 0%Z then None else Some 0%Z.

Definition witness_hw_ops : tile_hw_ops := {|
  thw_eval_int := fun z => Some z;
  thw_eval_sci := exact_int_eval_sci;
  thw_eval_ratio := exact_int_eval_ratio;
  thw_bin_op := exact_int_bin_op;
  thw_uop := exact_int_uop;
  thw_lut_op := exact_int_lut_op;
  thw_act_op := exact_int_act_op;
  thw_red_step := fun rop acc x =>
    match rop with TileRedAdd => Some (acc + x)%Z | TileRedMax => Some (Z.max acc x) end;
  thw_matmul := fun _ _ _ _ _ _ _ acc _ => Some acc;
  thw_transpose := fun _ _ _ _ g => Some (fun r c => g c r);
  thw_bcast_row := fun _ _ g => fun _ c => g 0%nat c;
  thw_causal_select := fun _ _ _ g => Some g;
  thw_affine_scan := fun _ _ _ _ _ _ init => Some init
|}.

Lemma witness_hw_ops_extensional : tile_hw_extensional witness_hw_ops.
Proof.
  repeat split.
  - intros dt dr m k n l1 l2 r1 r2 a1 a2 is_acc out _ _ Ha H.
    injection H as <-. exists a2. split; [reflexivity | exact Ha].
  - intros be dt rows cols g1 g2 out Hg H.
    injection H as <-. exists (fun r c => g2 c r).
    split; [reflexivity | intros r c; apply Hg].
  - intros p f g1 g2 r c Hg. apply Hg.
  - intros w off fv g1 g2 out Hg H.
    injection H as <-. exists g2. split; [reflexivity | exact Hg].
  - intros o0 o1 p f a1 a2 b1 b2 i1 i2 out _ _ Hi H.
    injection H as <-. exists i2. split; [reflexivity | exact Hi].
Qed.

Theorem nki_hw_laws_bounded_inhabited : nki_hw_laws TilePolicyBounded witness_hw_ops.
Proof.
  constructor.
  - exact witness_hw_ops_extensional.
  - reflexivity.
  - intros e _. unfold witness_hw_ops, exact_int_eval_sci; cbn.
    destruct (0 <=? e)%Z; [f_equal; lia | reflexivity].
  - intros sc x. reflexivity.
  - intros _ [] sc x; reflexivity.
  - intro x. reflexivity.
  - intros neg1 x H _. injection H as <-. cbn. f_equal. lia.
  - intro x. reflexivity.
  - intro x. reflexivity.
Qed.

Theorem mosaic_hw_laws_bounded_inhabited : mosaic_hw_laws TilePolicyBounded witness_hw_ops.
Proof.
  constructor.
  - exact witness_hw_ops_extensional.
  - intros be dt rows cols g _ _. reflexivity.
  - intros num den _ Hfp.
    assert (Hden : den <> 0%Z).
    { unfold ratio_fp32_exactb in Hfp. destruct (Z.eqb_spec den 0%Z); [discriminate | exact n]. }
    unfold ratio_to_mosaic_float, eval_mosaic_float, witness_hw_ops, exact_int_eval_ratio; cbn.
    destruct (Z.eqb_spec den 0%Z); [contradiction | reflexivity].
  - intros _ num den Hd.
    unfold ratio_to_mosaic_float, eval_mosaic_float, witness_hw_ops, exact_int_eval_ratio; cbn.
    destruct (Z.eqb_spec den 0%Z); [contradiction | reflexivity].
  - intros _ m e [He1 He2].
    unfold witness_hw_ops, exact_int_eval_ratio, exact_int_eval_sci; cbn.
    assert (Hneg : (0 <=? e)%Z = false) by (apply Z.leb_gt; lia).
    assert (Hpow_pos : (0 < Z.pow 10 (- e))%Z) by (apply Z.pow_pos_nonneg; lia).
    destruct (Z.eqb_spec (Z.pow 10 (- e)) 0%Z); [lia|].
    rewrite Hneg. reflexivity.
  - intros _ lop sc x y H. injection H as <-. destruct lop; reflexivity.
  - intro x. reflexivity.
  - intro x. reflexivity.
  - intros p f g r c _ _. reflexivity.
Qed.

(** ** 3. End-to-End Concrete Programs: Trainium NKI & Google TPU Mosaic *)

Definition hbm_decl_in (bid : nat) (nm : string) (p f : nat) (dt : tile_dtype) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst (Z.of_nat p); TixConst (Z.of_nat f)] [p; f] dt false false.

Definition hbm_decl_out (bid : nat) (nm : string) (p f : nat) (dt : tile_dtype) : tile_hbm_decl :=
  mk_tile_hbm_decl bid nm [TixConst (Z.of_nat p); TixConst (Z.of_nat f)] [p; f] dt true false.

Definition ref_hbm_slice_2d (bid : nat) (nm : string) (r0 r1 c0 c1 : tix_expr) : tile_ref :=
  mk_tile_ref (TbrHbm bid nm) [TisRange r0 r1; TisRange c0 c1].

(** (A) Trainium NKI exact elementwise kernel: [Y = X + 16777216] (NCv2, [TilePolicyExact]). *)
Definition tp_nki_elemwise_exact : tile_program :=
  mk_tile_program "nki_elemwise_exact" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_sbuf" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y_sbuf" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_sbuf") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsElemScalar (tile_var_ref 1%nat "y_sbuf") (tile_var_ref 0%nat "x_sbuf")
        TileBinAdd (TscInt 16777216%Z) None false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 1%nat "y_sbuf") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (B) Trainium NKI GEMM K-loop with [TamOnLoopIv] (NCv2 & NCv3, [TilePolicyBounded]). *)
Definition tp_nki_gemm_kloop : tile_program :=
  mk_tile_program "nki_gemm_kloop" "nc_v2"
    [ hbm_decl_in 0%nat "A" 128%nat 256%nat TileBF16;
      hbm_decl_in 1%nat "B" 128%nat 256%nat TileBF16;
      hbm_decl_out 2%nat "C" 128%nat 128%nat TileF32 ]
    ["A"; "B"] ["C"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "a_tile" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile" 128%nat [128%nat] TileF32 false;
      TsAllocAccum 0%Z "acc" 128%nat 128%nat;
      TsFor "ki" (TixConst 0%Z) (TixConst 2%Z) (TixConst 1%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile") (hbm_var_ref 0%nat "A") 128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile") (hbm_var_ref 1%nat "B") 128%nat 128%nat false;
          TsContraction 0%Z (accum_var_ref 0%Z "acc")
            (tile_var_ref 0%nat "a_tile") (tile_var_ref 1%nat "b_tile")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki") false ];
      TsAccumDrain (tile_var_ref 2%nat "c_tile") 0%Z "acc" 128%nat 128%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C") (tile_var_ref 2%nat "c_tile") 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (B') Fix L-1b positive control: non-unit-step GEMM K-loop [0..256 step 128]
    with [TamOnLoopIv "ki"] rewritten cleanly to [NsMatmulLoopStep ... "ki_i"]. *)
Definition tp_nki_gemm_kloop_step128 : tile_program :=
  mk_tile_program "nki_gemm_kloop_step128" "nc_v2"
    [ hbm_decl_in 0%nat "A" 128%nat 256%nat TileBF16;
      hbm_decl_in 1%nat "B" 128%nat 256%nat TileBF16;
      hbm_decl_out 2%nat "C" 128%nat 128%nat TileF32 ]
    ["A"; "B"] ["C"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "a_tile" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_tile" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 2%nat "c_tile" 128%nat [128%nat] TileF32 false;
      TsAllocAccum 0%Z "acc" 128%nat 128%nat;
      TsFor "ki" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_tile")
            (ref_hbm_slice_2d 0%nat "A" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "ki") (TixAdd (TixVar "ki") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_tile")
            (ref_hbm_slice_2d 1%nat "B" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "ki") (TixAdd (TixVar "ki") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsContraction 0%Z (accum_var_ref 0%Z "acc")
            (tile_var_ref 0%nat "a_tile") (tile_var_ref 1%nat "b_tile")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "ki") false ];
      TsAccumDrain (tile_var_ref 2%nat "c_tile") 0%Z "acc" 128%nat 128%nat None false;
      TsHbmStore (hbm_var_ref 2%nat "C") (tile_var_ref 2%nat "c_tile") 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (C) Trainium2 NCv3 [LNC=2] kernel with [TsCoreBarrier] (Fix H6). *)
Definition tp_nki_ncv3_lnc2 : tile_program :=
  mk_tile_program "nki_ncv3_lnc2" "nc_v3"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 2%Z false
    [ TsAllocTile 0%nat "x_sbuf" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_sbuf") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsCoreBarrier None;
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 0%nat "x_sbuf") 128%nat 128%nat;
      TsFreeTile 0%nat ].

(** (D) Trainium NKI normalized non-unit-step loop (Fix L1 positive control). *)
Definition tp_nki_norm_loop : tile_program :=
  mk_tile_program "nki_norm_loop" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 256%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 256%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "t_sbuf" 128%nat [128%nat] TileF32 false;
      TsFor "k" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkSequential
        [ TsHbmLoad (tile_var_ref 0%nat "t_sbuf")
            (ref_hbm_slice_2d 0%nat "X" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmStore
            (ref_hbm_slice_2d 1%nat "Y" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z)))
            (tile_var_ref 0%nat "t_sbuf") 128%nat 128%nat ];
      TsFreeTile 0%nat ].

(** (E) Google TPU Mosaic exact elementwise kernel: [Y = -0.5 * X] (v5e & v6e, [TilePolicyExact]). *)
Definition tp_mos_elemwise_exact : tile_program :=
  mk_tile_program "mos_elemwise_exact" "tpu_v5e"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_vmem" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y_vmem" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_vmem")
        (ref_hbm_slice_2d 0%nat "X" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        128%nat 128%nat false;
      TsElemScalar (tile_var_ref 1%nat "y_vmem") (tile_var_ref 0%nat "x_vmem")
        TileBinMul (TscRatio (-1)%Z 2%Z) None false (Some (128%nat, 128%nat));
      TsHbmStore
        (ref_hbm_slice_2d 1%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 1%nat "y_vmem") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (F) Google TPU Mosaic GEMM K-loop with zeroed MXU operands & affine HBM slices (v5e & v6e). *)
Definition tp_mos_gemm_kloop : tile_program :=
  mk_tile_program "mos_gemm_kloop" "tpu_v5e"
    [ hbm_decl_in 0%nat "A" 128%nat 256%nat TileBF16;
      hbm_decl_in 1%nat "B" 256%nat 128%nat TileBF16;
      hbm_decl_out 2%nat "C" 128%nat 128%nat TileF32 ]
    ["A"; "B"] ["C"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "a_vmem" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 1%nat "b_vmem" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 2%nat "c_vmem" 128%nat [128%nat] TileF32 true;
      TsFor "k" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_vmem")
            (ref_hbm_slice_2d 0%nat "A" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_vmem")
            (ref_hbm_slice_2d 1%nat "B" (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsContraction 0%Z (tile_var_ref 2%nat "c_vmem")
            (tile_var_ref 0%nat "a_vmem") (tile_var_ref 1%nat "b_vmem")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "k") false ];
      TsHbmStore
        (ref_hbm_slice_2d 2%nat "C" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 2%nat "c_vmem") 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** (F') Fix M-6 negative control: unzeroed MXU operand ([a_vmem] has [zeroed = false]). *)
Definition tp_mos_gemm_unzeroed : tile_program :=
  mk_tile_program "mos_gemm_unzeroed" "tpu_v5e"
    [ hbm_decl_in 0%nat "A" 128%nat 256%nat TileBF16;
      hbm_decl_in 1%nat "B" 256%nat 128%nat TileBF16;
      hbm_decl_out 2%nat "C" 128%nat 128%nat TileF32 ]
    ["A"; "B"] ["C"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "a_vmem" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "b_vmem" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 2%nat "c_vmem" 128%nat [128%nat] TileF32 true;
      TsFor "k" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a_vmem")
            (ref_hbm_slice_2d 0%nat "A" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b_vmem")
            (ref_hbm_slice_2d 1%nat "B" (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsContraction 0%Z (tile_var_ref 2%nat "c_vmem")
            (tile_var_ref 0%nat "a_vmem") (tile_var_ref 1%nat "b_vmem")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "k") false ];
      TsHbmStore
        (ref_hbm_slice_2d 2%nat "C" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 2%nat "c_vmem") 128%nat 128%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition alloc_and_compile (arch : string) (target : baseline_target)
    (pol : tile_numerical_policy) (tp : tile_program) : option compiled_tile_artifact :=
  match allocate_tile_program arch tp with
  | None => None
  | Some pl => compile_tile_program_to_artifact target pol tp pl
  end.

Definition artifact_summary (o : option compiled_tile_artifact)
    : option (string * string * Z * list string) :=
  match o with
  | None => None
  | Some a => Some (cta_backend a, cta_policy a, cta_lnc_cores a, cta_premises a)
  end.

Theorem e2e_nki_positive_regressions :
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_elemwise_exact)
    = Some ("neuron-nki", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_nki_gemm_kloop)
    = Some ("neuron-nki", "bounded", 1%Z, ["trn_nc_matmul_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "nc_v3" (trn2_default_target "dev") TilePolicyBounded tp_nki_gemm_kloop)
    = Some ("neuron-nki", "bounded", 1%Z, ["trn_nc_matmul_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_nki_gemm_kloop_step128)
    = Some ("neuron-nki", "bounded", 1%Z, ["trn_nc_matmul_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "nc_v3" (trn2_default_target "dev") TilePolicyExact tp_nki_ncv3_lnc2)
    = Some ("neuron-nki", "exact", 2%Z, []) /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_norm_loop)
    = Some ("neuron-nki", "exact", 1%Z, []).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem e2e_mosaic_positive_regressions :
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact tp_mos_elemwise_exact)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyExact tp_mos_elemwise_exact)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_gemm_kloop)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyBounded tp_mos_gemm_kloop)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Symbolic end-to-end refinement instantiations on REAL [tile_hw_exact_ieee]:
    proves non-vacuously that compiled exact NKI & Mosaic artifacts inherit
    [compile_tile_program_to_artifact_sound] on IEEE-754 binary32 hardware. *)
Theorem e2e_nki_elemwise_exact_refinement_witness :
  exists pl art nk gen st_s,
    allocate_tile_program "nc_v2" tp_nki_elemwise_exact = Some pl /\
    compile_tile_program_to_artifact (trn1_default_target "dev") TilePolicyExact
      tp_nki_elemwise_exact pl = Some art /\
    cta_premises art = [] /\
    cta_lnc_cores art = 1%Z /\
    emit_verified_nki_kernel (trn1_default_target "dev") nk =
      Some (cta_code art, cta_manifest_json art) /\
    nki_target_gen (trn1_default_target "dev") = Some gen /\
    nki_lifecycle_run_stmts gen (nki_target_sbuf_bytes gen) [] (nk_body nk)
      trn_lifecycle_init = Some st_s /\
    (forall st st',
       eval_nki_stmts (nki_meta_of_stmts (nk_body nk)) tile_hw_exact_ieee st (nk_body nk) st' ->
       exists st0_alloc st_t,
         hbm_alloc_frame
           (nki_hbm_alloc_names (tp_param_names tp_nki_elemwise_exact)
              (tp_hbm_decls tp_nki_elemwise_exact)) st st0_alloc /\
         eval_tile_stmts tile_hw_exact_ieee st0_alloc (tp_body tp_nki_elemwise_exact) st_t /\
         tile_state_agree_except_list (nki_synth_vars (tp_body tp_nki_elemwise_exact)) st' st_t).
Proof.
  destruct (allocate_tile_program "nc_v2" tp_nki_elemwise_exact) as [pl|] eqn:Hal;
    [|vm_compute in Hal; discriminate].
  destruct (compile_tile_program_to_artifact (trn1_default_target "dev") TilePolicyExact
              tp_nki_elemwise_exact pl) as [art|] eqn:Hcomp;
    [|vm_compute in Hal; injection Hal as <-; vm_compute in Hcomp; discriminate].
  pose proof (compile_tile_program_to_artifact_sound _ _ _ _ _ Hcomp)
    as [_ [_ [_ [Hprem [[Hbe [Hlnc [nk [gen [st_s [Hemit [Hgen [_ [_ [Hrun [_ Href]]]]]]]]]]] | [Hbe _]]]]]].
  - exists pl, art, nk, gen, st_s.
    repeat split; try assumption; [exact (Hprem eq_refl) |].
    intros st st' Hev.
    exact (Href tile_hw_exact_ieee st st' nki_hw_laws_exact_ieee (or_introl eq_refl) Hev).
  - exfalso. vm_compute in Hal. injection Hal as <-.
    vm_compute in Hcomp. injection Hcomp as <-.
    cbn in Hbe. discriminate.
Qed.

Theorem e2e_mos_elemwise_exact_refinement_witness :
  exists pl art mk gen st_s,
    allocate_tile_program "tpu_v5e" tp_mos_elemwise_exact = Some pl /\
    compile_tile_program_to_artifact (tpu_v5e_default_target "dev") TilePolicyExact
      tp_mos_elemwise_exact pl = Some art /\
    cta_premises art = [] /\
    cta_lnc_cores art = 1%Z /\
    emit_verified_mosaic_kernel (tpu_v5e_default_target "dev") mk =
      Some (cta_code art, cta_manifest_json art) /\
    mosaic_target_gen (tpu_v5e_default_target "dev") = Some gen /\
    mosaic_dma_run_stmts (tpu_vmem_bytes_limit gen) (mk_body mk) tpu_dma_init = Some st_s /\
    (forall st st',
       eval_mosaic_stmts (mosaic_vmem_vars (mk_body mk)) (mosaic_vmem_shapes (mk_body mk)) tile_hw_exact_ieee st (mk_body mk) st' ->
       exists st_t,
         eval_tile_stmts tile_hw_exact_ieee st (tp_body tp_mos_elemwise_exact) st_t /\
         tile_state_equiv st' st_t).
Proof.
  destruct (allocate_tile_program "tpu_v5e" tp_mos_elemwise_exact) as [pl|] eqn:Hal;
    [|vm_compute in Hal; discriminate].
  destruct (compile_tile_program_to_artifact (tpu_v5e_default_target "dev") TilePolicyExact
              tp_mos_elemwise_exact pl) as [art|] eqn:Hcomp;
    [|vm_compute in Hal; injection Hal as <-; vm_compute in Hcomp; discriminate].
  pose proof (compile_tile_program_to_artifact_sound _ _ _ _ _ Hcomp)
    as [_ [_ [_ [Hprem [[Hbe _] | [Hbe [Hlnc [mk [gen [st_s [Hemit [Hgen [_ [_ [Hrun Href]]]]]]]]]]]]]]].
  - exfalso. vm_compute in Hal. injection Hal as <-.
    vm_compute in Hcomp. injection Hcomp as <-.
    cbn in Hbe. discriminate.
  - exists pl, art, mk, gen, st_s.
    repeat split; try assumption; [exact (Hprem eq_refl) |].
    intros st st' Hev.
    exact (Href tile_hw_exact_ieee st st' mosaic_hw_laws_exact_ieee Hev).
Qed.

(** Fix M-4 symbolic regression: 1D Mosaic DMA ([cols = 0]) copies column 0 across [rows]. *)
Theorem mos_dma_load_1d_copies_col0 : forall hw st rows,
  exists st',
    eval_mosaic_stmt (fun nm => String.eqb nm "x_vmem") (fun _ => None) hw st
      (MsEnqueueDma 0%Z 0%nat 512%Z "X" [MidxConst 0%Z] "x_vmem" [MidxConst 0%Z] rows 0%nat) st' /\
    forall r, (r < rows)%nat -> tes_sbuf st' "x_vmem" r 0%nat = tes_hbm st "X" r 0%nat.
Proof.
  intros hw st rows.
  eexists. split.
  - eapply EvalMosDmaLoad; reflexivity.
  - intros r Hr. unfold mosaic_write_window. cbn -[Nat.ltb Nat.sub].
    apply Nat.ltb_lt in Hr. rewrite Hr. cbn -[Nat.sub].
    rewrite Nat.sub_0_r. reflexivity.
Qed.

(** ** 4. H1 & M-5 Regression Controls: Exact Scalar, Sqrt, Narrowing Cast & [MsVpuScalar] Rejection *)

Definition tp_nki_with_op (op : tile_stmt) (dst_dt : tile_dtype) : tile_program :=
  mk_tile_program "nki_h1_test" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat dst_dt ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_sbuf" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y_sbuf" 128%nat [128%nat] dst_dt false;
      TsHbmLoad (tile_var_ref 0%nat "x_sbuf") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      op;
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 1%nat "y_sbuf") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_nki_widen_bf16_to_f32 : tile_program :=
  mk_tile_program "nki_h1_widen" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileBF16;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_sbuf" 128%nat [128%nat] TileBF16 false;
      TsAllocTile 1%nat "y_sbuf" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_sbuf") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsElemUnaryExact (tile_var_ref 1%nat "y_sbuf") (tile_var_ref 0%nat "x_sbuf")
        (TileUnaryCast TileF32) false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 1%nat "y_sbuf") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_mos_with_op (op : tile_stmt) (dst_dt : tile_dtype) : tile_program :=
  mk_tile_program "mos_h1_test" "tpu_v5e"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat dst_dt ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_vmem" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "y_vmem" 128%nat [128%nat] dst_dt false;
      TsHbmLoad (tile_var_ref 0%nat "x_vmem")
        (ref_hbm_slice_2d 0%nat "X" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        128%nat 128%nat false;
      op;
      TsHbmStore
        (ref_hbm_slice_2d 1%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 1%nat "y_vmem") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem h1_exact_policy_negative_and_positive_controls :
  (* Direct Layer 2 scalar exactness gates *)
  nki_scalar_exact_okb (NsvInt 16777216%Z) = true /\
  nki_scalar_exact_okb (NsvInt 16777217%Z) = false /\
  nki_scalar_exact_okb (NsvSci 1%Z (-5)%Z) = false /\
  nki_scalar_exact_okb (NsvSci 333333333%Z (-9)%Z) = false /\
  nki_scalar_exact_okb (NsvRatio 1%Z 3%Z) = false /\
  nki_scalar_exact_okb (NsvRatio (-1)%Z 2%Z) = true /\
  tile_scalar_mos_exact_okb (TscInt 16777217%Z) = false /\
  tile_scalar_mos_exact_okb (TscSci 1%Z (-5)%Z) = false /\
  tile_scalar_mos_exact_okb (TscRatio 1%Z 3%Z) = false /\
  tile_scalar_mos_exact_okb (TscRatio 1%Z 8192%Z) = false /\
  tile_scalar_mos_exact_okb (TscRatio (-1)%Z 2%Z) = true /\
  (* Fix M-5: Direct Layer 2 Mosaic MsVpuScalar exactness gate *)
  mosaic_policy_okb TilePolicyExact
    [MsVpuScalar (Some (0%nat, "x")) 1%nat "y" MscAdd (MfltInt 16777217%Z) (Some (128%nat, 128%nat))] = false /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuScalar (Some (0%nat, "x")) 1%nat "y" MscMul (MfltSci 1%Z (-5)%Z) (Some (128%nat, 128%nat))] = false /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuScalar (Some (0%nat, "x")) 1%nat "y" MscMul (MfltSci 333333333333%Z (-12)%Z) (Some (128%nat, 128%nat))] = false /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuScalar (Some (0%nat, "x")) 1%nat "y" MscMul (MfltSci (-500000000000)%Z (-12)%Z) (Some (128%nat, 128%nat))] = true /\
  (* Direct Layer 2 AST non-exact op gates: NkiActSqrt, narrowing NsSbufCopy, MunSqrt, MunCastBf16 *)
  nki_policy_okb TilePolicyExact
    [NsActivation (nki_var_ref "y") (nki_var_ref "x") NkiActSqrt None] = false /\
  nki_policy_okb TilePolicyExact
    [ NsSbufAlloc 0%nat "x" (Build_trn_sbuf_rect 0%Z 128%Z 0%Z 512%Z) NkiF32 false;
      NsSbufAlloc 1%nat "y" (Build_trn_sbuf_rect 0%Z 128%Z 512%Z 256%Z) NkiBF16 false;
      NsSbufCopy (nki_var_ref "y") (nki_var_ref "x") ] = false /\
  nki_policy_okb TilePolicyExact
    [ NsSbufAlloc 0%nat "x" (Build_trn_sbuf_rect 0%Z 128%Z 0%Z 256%Z) NkiBF16 false;
      NsSbufAlloc 1%nat "y" (Build_trn_sbuf_rect 0%Z 128%Z 256%Z 512%Z) NkiF32 false;
      NsSbufCopy (nki_var_ref "y") (nki_var_ref "x") ] = true /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuUnary 0%nat 1%nat "x" "y" MunSqrt None (Some (128%nat, 128%nat))] = false /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuUnary 0%nat 1%nat "x" "y" MunCastBf16 None (Some (128%nat, 128%nat))] = false /\
  mosaic_policy_okb TilePolicyExact
    [MsVpuUnary 0%nat 1%nat "x" "y" MunCastF32 None (Some (128%nat, 128%nat))] = true /\
  (* End-to-end compile rejections under TilePolicyExact *)
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact
    (tp_nki_with_op
       (TsElemScalar (tile_var_ref 1%nat "y_sbuf") (tile_var_ref 0%nat "x_sbuf")
          TileBinAdd (TscInt 16777217%Z) None false (Some (128%nat, 128%nat))) TileF32) = None /\
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact
    (tp_nki_with_op
       (TsElemUnaryExact (tile_var_ref 1%nat "y_sbuf") (tile_var_ref 0%nat "x_sbuf")
          TileUnarySqrt false (Some (128%nat, 128%nat))) TileF32) = None /\
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact
    (tp_nki_with_op
       (TsElemUnaryExact (tile_var_ref 1%nat "y_sbuf") (tile_var_ref 0%nat "x_sbuf")
          (TileUnaryCast TileBF16) false (Some (128%nat, 128%nat))) TileBF16) = None /\
  alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact
    (tp_mos_with_op
       (TsElemScalar (tile_var_ref 1%nat "y_vmem") (tile_var_ref 0%nat "x_vmem")
          TileBinMul (TscRatio 1%Z 8192%Z) None false (Some (128%nat, 128%nat))) TileF32) = None /\
  alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact
    (tp_mos_with_op
       (TsElemUnaryExact (tile_var_ref 1%nat "y_vmem") (tile_var_ref 0%nat "x_vmem")
          TileUnarySqrt false (Some (128%nat, 128%nat))) TileF32) = None /\
  alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact
    (tp_mos_with_op
       (TsElemUnaryExact (tile_var_ref 1%nat "y_vmem") (tile_var_ref 0%nat "x_vmem")
          (TileUnaryCast TileBF16) false (Some (128%nat, 128%nat))) TileBF16) = None /\
  (* Matching positive control: widening BF16 -> F32 accepted under TilePolicyExact *)
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_widen_bf16_to_f32)
    = Some ("neuron-nki", "exact", 1%Z, []).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 5. H-1, H2, H-3, M-1 & M-6 Regression Controls: Path-Sound Lifecycle, Shadowing, Uniqueness & MXU Zeroing *)

Definition r_a : trn_sbuf_rect := Build_trn_sbuf_rect 0%Z 128%Z 0%Z 256%Z.
Definition r_b : trn_sbuf_rect := Build_trn_sbuf_rect 0%Z 128%Z 256%Z 256%Z.
Definition r_c : trn_sbuf_rect := Build_trn_sbuf_rect 0%Z 128%Z 512%Z 512%Z.

Definition mk_raw_nki (nm : string) (params : list string) (body : list nki_stmt) : nki_kernel :=
  mk_nki_kernel nm params ["C"] false 1%Z body.

Definition v_buf0 : tpu_vmem_buf := Build_tpu_vmem_buf 0%Z 65536%Z.
Definition v_buf1 : tpu_vmem_buf := Build_tpu_vmem_buf 65536%Z 65536%Z.
Definition v_buf2 : tpu_vmem_buf := Build_tpu_vmem_buf 131072%Z 65536%Z.

Definition mk_raw_mos (body : list mosaic_stmt) : mosaic_kernel :=
  mk_mosaic_kernel "mos_h2_test"
    [mk_mosaic_hbm_arg "X" [128%nat; 128%nat] MosF32] body.

Theorem h2_path_sound_lifecycle_and_dma_controls :
  (* NKI H2 Negative 1: Unbalanced NsIfGuard (PSUM write in then_b, empty else_b) *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_if_unbal" ["A"; "B"]
       [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
         NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
         NsSbufAlloc 2%nat "c" r_c NkiF32 false;
         NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
         NsIfGuard (NcondCmp NcmpLt (NixConst 0%Z) (NixConst 1%Z))
           [NsMatmul 0%Z "acc" (nki_var_ref "a") (nki_var_ref "b") false false]
           [];
         NsPsumDrain 0%Z (nki_var_ref "c") "acc" false;
         NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  (* NKI H2 Negative 2: Unconditional PSUM overwrite inside NsFor without drain *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_for_psum_ovw" ["A"; "B"]
       [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
         NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
         NsSbufAlloc 2%nat "c" r_c NkiF32 false;
         NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
         NsFor "ki" (NixConst 4%Z)
           [NsMatmul 0%Z "acc" (nki_var_ref "a") (nki_var_ref "b") false false];
         NsPsumDrain 0%Z (nki_var_ref "c") "acc" false;
         NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  (* NKI H2 Negative 3: Unbound NsMatmulLoopStep IV outside any enclosing NsFor *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_unbound_ki" ["A"; "B"]
       [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
         NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
         NsSbufAlloc 2%nat "c" r_c NkiF32 false;
         NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
         NsMatmulLoopStep 0%Z "ki" "acc" (nki_var_ref "a") (nki_var_ref "b") false;
         NsPsumDrain 0%Z (nki_var_ref "c") "acc" false;
         NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  (* NKI H2 Negative 4: Zero-trip unsafe symbolic NsFor (PSUM write inside loop with symbolic N) *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_sym_zero_trip" ["A"; "B"]
       [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
         NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
         NsSbufAlloc 2%nat "c" r_c NkiF32 false;
         NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
         NsFor "ki" (NixVar "N")
           [NsMatmulLoopStep 0%Z "ki" "acc" (nki_var_ref "a") (nki_var_ref "b") false];
         NsPsumDrain 0%Z (nki_var_ref "c") "acc" false;
         NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  (* NKI H-1 Negative: Nested NsFor shadowing active outer loop IV "ki" *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_nested_iv_shadow" ["A"; "B"]
       [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
         NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
         NsSbufAlloc 2%nat "c" r_c NkiF32 false;
         NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
         NsFor "ki" (NixConst 2%Z)
           [ NsFor "ki" (NixConst 2%Z)
               [NsMatmulLoopStep 0%Z "ki" "acc" (nki_var_ref "a") (nki_var_ref "b") false];
             NsPsumDrain 0%Z (nki_var_ref "c") "acc" false ];
         NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  (* NKI H-1 Positive: Nested NsFor with distinct outer/inner loop IVs accepted *)
  is_some
    (emit_verified_nki_kernel (trn1_default_target "dev")
       (mk_raw_nki "pos_nested_distinct_iv" ["A"; "B"]
          [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
            NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
            NsSbufAlloc 2%nat "c" r_c NkiF32 false;
            NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
            NsFor "ko" (NixConst 2%Z)
              [ NsFor "ki" (NixConst 2%Z)
                  [NsMatmulLoopStep 0%Z "ki" "acc" (nki_var_ref "a") (nki_var_ref "b") false];
                NsPsumDrain 0%Z (nki_var_ref "c") "acc" false ];
            NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ])) = true /\
  (* NKI H-3 Negative: Duplicate SBUF var name, HBM param collision, and duplicate params *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_dup_sbuf_var" ["A"; "B"]
       [ NsSbufAlloc 0%nat "dup" r_a NkiF32 false;
         NsSbufAlloc 1%nat "dup" r_b NkiF32 false;
         NsSbufFree 1%nat; NsSbufFree 0%nat ]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_param_collision" ["A"; "B"]
       [ NsSbufAlloc 0%nat "A" r_a NkiF32 false;
         NsSbufFree 0%nat ]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "neg_dup_params" ["A"; "A"]
       [ NsSbufAlloc 0%nat "a" r_a NkiF32 false;
         NsSbufFree 0%nat ]) = None /\
  (* NKI H2 Positive: Balanced NsIfGuard + zero-trip-safe drained NsFor accepted *)
  is_some
    (emit_verified_nki_kernel (trn1_default_target "dev")
       (mk_raw_nki "pos_balanced_if_for" ["A"; "B"]
          [ NsSbufAlloc 0%nat "a" r_a NkiBF16 false;
            NsSbufAlloc 1%nat "b" r_b NkiBF16 false;
            NsSbufAlloc 2%nat "c" r_c NkiF32 false;
            NsPsumAlloc 0%Z "acc" 128%nat 128%nat;
            NsIfGuard (NcondCmp NcmpLt (NixConst 0%Z) (NixConst 1%Z))
              [ NsMatmul 0%Z "acc" (nki_var_ref "a") (nki_var_ref "b") false false;
                NsPsumDrain 0%Z (nki_var_ref "c") "acc" false ]
              [ NsMatmul 0%Z "acc" (nki_var_ref "a") (nki_var_ref "b") false false;
                NsPsumDrain 0%Z (nki_var_ref "c") "acc" false ];
            NsSbufFree 2%nat; NsSbufFree 1%nat; NsSbufFree 0%nat ])) = true /\
  (* Mosaic H2 Negative 1: MsFor leaving DMA semaphore in-flight *)
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos
       [ MsVmemAlloc 0%nat "x" [128%nat; 128%nat] MosF32 v_buf0 false;
         MsFor "k" 0%Z 2%Z 1%Z
           [ MsEnqueueDma 0%Z 0%nat 65536%Z "X" [MidxConst 0%Z; MidxConst 0%Z]
               "x" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat ];
         MsWaitDma 0%Z;
         MsVmemFree 0%nat ]) = None /\
  (* Mosaic H2 Negative 2: MsFor freeing outer VMEM tile inside loop *)
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos
       [ MsVmemAlloc 0%nat "x" [128%nat; 128%nat] MosF32 v_buf0 false;
         MsFor "k" 0%Z 2%Z 1%Z [MsVmemFree 0%nat] ]) = None /\
  (* Mosaic H-3 Negative: Duplicate VMEM var name & HBM arg collision *)
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos
       [ MsVmemAlloc 0%nat "dup" [128%nat; 128%nat] MosF32 v_buf0 false;
         MsVmemAlloc 1%nat "dup" [128%nat; 128%nat] MosF32 v_buf1 false;
         MsVmemFree 1%nat; MsVmemFree 0%nat ]) = None /\
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos
       [ MsVmemAlloc 0%nat "X" [128%nat; 128%nat] MosF32 v_buf0 false;
         MsVmemFree 0%nat ]) = None /\
  (* Mosaic M-1 Negative: Negative MsFor start rejected & MaccGtZero strict > 0 *)
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos [MsFor "k" (-1)%Z 2%Z 1%Z []]) = None /\
  lower_stmt_mos [] 0%Z
    (TsFor "k" (TixConst (-1)%Z) (TixConst 2%Z) (TixConst 1%Z) TlkReduce []) = None /\
  eval_mosaic_accum (fun _ => Some (-1)%Z) (MaccGtZero "k") = Some false /\
  eval_mosaic_accum (fun _ => Some 0%Z) (MaccGtZero "k") = Some false /\
  eval_mosaic_accum (fun _ => Some 1%Z) (MaccGtZero "k") = Some true /\
  (* Mosaic M-6 Negative: Unzeroed MXU operand rejected by allocator AND Mosaic printer *)
  allocate_tile_program "tpu_v5e" tp_mos_gemm_unzeroed = None /\
  emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
    (mk_raw_mos
       [ MsVmemAlloc 0%nat "a" [128%nat; 128%nat] MosBf16 v_buf0 false;
         MsVmemAlloc 1%nat "b" [128%nat; 128%nat] MosBf16 v_buf1 true;
         MsVmemAlloc 2%nat "c" [128%nat; 128%nat] MosF32 v_buf2 true;
         MsMatmul 0%nat 1%nat 2%nat "a" "b" "c" 128%nat 128%nat 128%nat MaccFalse;
         MsVmemFree 2%nat; MsVmemFree 1%nat; MsVmemFree 0%nat ]) = None /\
  (* Mosaic M-6 Positive: Zeroed MXU operands accepted by Mosaic printer *)
  is_some
    (emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
       (mk_raw_mos
          [ MsVmemAlloc 0%nat "a" [128%nat; 128%nat] MosBf16 v_buf0 true;
            MsVmemAlloc 1%nat "b" [128%nat; 128%nat] MosBf16 v_buf1 true;
            MsVmemAlloc 2%nat "c" [128%nat; 128%nat] MosF32 v_buf2 true;
            MsMatmul 0%nat 1%nat 2%nat "a" "b" "c" 128%nat 128%nat 128%nat MaccFalse;
            MsVmemFree 2%nat; MsVmemFree 1%nat; MsVmemFree 0%nat ])) = true /\
  (* Mosaic H2 Positive: MsFor with balanced Enqueue+Wait DMA accepted *)
  is_some
    (emit_verified_mosaic_kernel (tpu_v5e_default_target "dev")
       (mk_raw_mos
          [ MsVmemAlloc 0%nat "x" [128%nat; 128%nat] MosF32 v_buf0 false;
            MsFor "k" 0%Z 2%Z 1%Z
              [ MsEnqueueDma 0%Z 0%nat 65536%Z "X" [MidxConst 0%Z; MidxConst 0%Z]
                  "x" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat;
                MsWaitDma 0%Z ];
            MsVmemFree 0%nat ])) = true.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 6. H6, M1, M2, L1, L2 & Target-Isolation Regression Controls *)

Theorem h6_m1_m2_l1_l2_and_target_controls :
  (* H6: NCv2 rejects LNC=2 kernel even if given a valid placement *)
  (match allocate_tile_program "nc_v3" tp_nki_ncv3_lnc2 with
   | Some pl => compile_tile_program_to_artifact (trn1_default_target "dev") TilePolicyExact tp_nki_ncv3_lnc2 pl
   | None => None
   end) = None /\
  (* M1: TsLet fails closed on TPU Mosaic, accepted on NKI *)
  lower_stmt_mos [] 0%Z (TsLet "idx" (TixConst 0%Z)) = None /\
  alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact
    (mk_tile_program "mos_tslet_neg" "tpu_v5e"
       [hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32] ["X"] ["X"] [0%nat] [] [] 1%Z false
       [TsLet "idx" (TixConst 0%Z)]) = None /\
  lower_stmt_nki [] (TsLet "idx" (TixConst 0%Z)) = Some [NsLetIndex "idx" (NixConst 0%Z)] /\
  (* M2: TsBroadcastRow requires p = 128, unsliced, TbrTile *)
  lower_stmt_nki []
    (TsBroadcastRow (tile_var_ref 1%nat "dst") (tile_var_ref 0%nat "src") 64%nat 128%nat TileF32) = None /\
  lower_stmt_nki []
    (TsBroadcastRow (mk_tile_ref (TbrTile 1%nat "dst") [TisRange (TixConst 0%Z) (TixConst 128%Z)])
       (tile_var_ref 0%nat "src") 128%nat 128%nat TileF32) = None /\
  lower_stmt_nki []
    (TsBroadcastRow (tile_var_ref 1%nat "dst") (hbm_var_ref 0%nat "X") 128%nat 128%nat TileF32) = None /\
  lower_stmt_nki []
    (TsBroadcastRow (tile_var_ref 1%nat "dst") (tile_var_ref 0%nat "src") 128%nat 128%nat TileF32)
    = Some [NsStreamShuffleBcastRow "dst" "src" 128%nat] /\
  (* L1: TsFor normalization rejects step <= 0, iv_i collision, and body-bound lo *)
  lower_stmt_nki []
    (TsFor "k" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) TlkSequential
       [TsZeroTile 0%nat "t"]) = None /\
  lower_stmt_nki []
    (TsFor "k" (TixConst 0%Z) (TixConst 128%Z) (TixConst (-1)%Z) TlkSequential
       [TsZeroTile 0%nat "t"]) = None /\
  lower_stmt_nki []
    (TsFor "k" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkSequential
       [TsLet "tmp" (TixVar "k_i")]) = None /\
  lower_stmt_nki []
    (TsFor "k" (TixVar "m") (TixConst 256%Z) (TixConst 128%Z) TlkSequential
       [TsLet "m" (TixConst 1%Z)]) = None /\
  is_some
    (lower_stmt_nki []
       (TsFor "k" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkSequential
          [TsZeroTile 0%nat "t"])) = true /\
  (* L2 (Python 3 keywords): rejected in NKI kernel name & parameter names *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "def" ["A"] [NsCoreBarrier None]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "class" ["A"] [NsSbufAlloc 0%nat "a" r_a NkiF32 true; NsSbufFree 0%nat]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "ok_k" ["return"] [NsSbufAlloc 0%nat "a" r_a NkiF32 true; NsSbufFree 0%nat]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "ok_k" ["async"] [NsSbufAlloc 0%nat "a" r_a NkiF32 true; NsSbufFree 0%nat]) = None /\
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_raw_nki "ok_k" ["None"] [NsSbufAlloc 0%nat "a" r_a NkiF32 true; NsSbufFree 0%nat]) = None /\
  (* L2 (NsIfGuard branch env merge): FP8 tile allocated in then_b detected by subsequent matmul *)
  nki_stmts_has_fp8_matmul
    [ NsIfGuard (NcondCmp NcmpLt (NixConst 0%Z) (NixConst 1%Z))
        [NsSbufAlloc 0%nat "fp8_w" r_a NkiF8E4M3 false]
        [NsSbufAlloc 1%nat "other" r_b NkiBF16 false];
      NsMatmul 0%Z "acc" (nki_var_ref "fp8_w") (nki_var_ref "other") false false ] = true /\
  (* Target isolation: CUDA A100 & H100 rejected *)
  (match allocate_tile_program "nc_v2" tp_nki_elemwise_exact with
   | Some pl =>
       compile_tile_program_to_artifact (a100_default_target "dev") TilePolicyExact tp_nki_elemwise_exact pl
   | None => None
   end) = None /\
  (match allocate_tile_program "tpu_v5e" tp_mos_elemwise_exact with
   | Some pl =>
       compile_tile_program_to_artifact (h100_default_target "dev") TilePolicyExact tp_mos_elemwise_exact pl
   | None => None
   end) = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 7. TPU Mosaic Broadcast Support Regressions ([TscRef] Row-Vector & [TsBroadcastRow]) *)

Definition tp_mos_row_vec_bcast : tile_program :=
  mk_tile_program "mos_row_vec_bcast" "tpu_v5e"
    [ hbm_decl_in 0%nat "X" 128%nat 64%nat TileF32;
      hbm_decl_in 1%nat "S" 128%nat 1%nat TileF32;
      hbm_decl_out 2%nat "Y" 128%nat 64%nat TileF32 ]
    ["X"; "S"] ["Y"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_v" 128%nat [64%nat] TileF32 false;
      TsAllocTile 1%nat "s_v" 128%nat [1%nat] TileF32 false;
      TsAllocTile 2%nat "y_v" 128%nat [64%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_v")
        (ref_hbm_slice_2d 0%nat "X" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        128%nat 64%nat false;
      TsHbmLoad (tile_var_ref 1%nat "s_v")
        (ref_hbm_slice_2d 1%nat "S" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 1%Z))
        128%nat 1%nat false;
      TsElemScalar (tile_var_ref 2%nat "y_v") (tile_var_ref 0%nat "x_v")
        TileBinMul (TscRef (tile_var_ref 1%nat "s_v")) None false (Some (128%nat, 64%nat));
      TsHbmStore
        (ref_hbm_slice_2d 2%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        (tile_var_ref 2%nat "y_v") 128%nat 64%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_mos_bcast_row : tile_program :=
  mk_tile_program "mos_bcast_row" "tpu_v5e"
    [ hbm_decl_in 0%nat "W" 1%nat 64%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 64%nat TileF32 ]
    ["W"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "w_v" 1%nat [64%nat] TileF32 false;
      TsAllocTile 1%nat "y_v" 128%nat [64%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "w_v")
        (ref_hbm_slice_2d 0%nat "W" (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst 64%Z))
        1%nat 64%nat false;
      TsBroadcastRow (tile_var_ref 1%nat "y_v") (tile_var_ref 0%nat "w_v") 128%nat 64%nat TileF32;
      TsHbmStore
        (ref_hbm_slice_2d 1%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        (tile_var_ref 1%nat "y_v") 128%nat 64%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_mos_row_vec_bcast_bad_shape : tile_program :=
  mk_tile_program "mos_row_vec_bad" "tpu_v5e"
    [ hbm_decl_in 0%nat "X" 128%nat 64%nat TileF32;
      hbm_decl_in 1%nat "S" 1%nat 64%nat TileF32;
      hbm_decl_out 2%nat "Y" 128%nat 64%nat TileF32 ]
    ["X"; "S"] ["Y"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_v" 128%nat [64%nat] TileF32 false;
      TsAllocTile 1%nat "s_v" 1%nat [64%nat] TileF32 false;
      TsAllocTile 2%nat "y_v" 128%nat [64%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_v")
        (ref_hbm_slice_2d 0%nat "X" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        128%nat 64%nat false;
      TsHbmLoad (tile_var_ref 1%nat "s_v")
        (ref_hbm_slice_2d 1%nat "S" (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst 64%Z))
        1%nat 64%nat false;
      TsElemScalar (tile_var_ref 2%nat "y_v") (tile_var_ref 0%nat "x_v")
        TileBinMul (TscRef (tile_var_ref 1%nat "s_v")) None false (Some (128%nat, 64%nat));
      TsHbmStore
        (ref_hbm_slice_2d 2%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        (tile_var_ref 2%nat "y_v") 128%nat 64%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem mos_broadcast_regressions :
  (* [TscRef] column-vector [p, 1] broadcast compiles in exact & bounded modes on v5e & v6e *)
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact tp_mos_row_vec_bcast)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyExact tp_mos_row_vec_bcast)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_row_vec_bcast)
    = Some ("mosaic-tpu", "bounded", 1%Z, []) /\
  (* [TsBroadcastRow] [1, f] -> [p, f] now lowers to [MsVpuUnary MunCopy] (zero arithmetic,
     no [mhl_add_zero_bounded]), compiling cleanly in BOTH exact & bounded modes on v5e & v6e! *)
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_bcast_row)
    = Some ("mosaic-tpu", "bounded", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyBounded tp_mos_bcast_row)
    = Some ("mosaic-tpu", "bounded", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact tp_mos_bcast_row)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyExact tp_mos_bcast_row)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  (* Shape-mismatch negative control: [1, 64] tile rejected as [TscRef] row-vector operand *)
  alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_row_vec_bcast_bad_shape = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 8. Wave 1 Regressions: Per-Row SBUF Scale, T5(b), Sliced [TsTranspose], & TPU Multi-Semaphore Async DMA *)

(** 8a. Per-row SBUF scale witness for [EvalElemLut] and [EvalNkiActivation]:
    When row 0 has scale [3] and row 1 has scale [7] on constant input [10],
    both tile and NKI semantics produce [30] on row 0 and [70] on row 1 (never broadcast [30]!). *)
Theorem wave1_per_row_sbuf_scale_semantics_witness :
  let st0 :=
    sbuf_set
      (sbuf_set
         (mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
            (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
            (fun _ => TileF32) (fun _ => []))
         "x" (fun _ _ => 10%Z))
      "sc" (fun r _ => if Nat.eqb r 0%nat then 3%Z else 7%Z) in
  (exists st_t,
     eval_tile_stmt witness_hw_ops st0
       (TsElemLut (tile_var_ref 2%nat "y") (tile_var_ref 0%nat "x")
          TileLutExp (Some (TscRef (tile_var_ref 1%nat "sc"))) None false (Some (2%nat, 2%nat)))
       st_t /\
     tes_sbuf st_t "y" 0%nat 0%nat = 30%Z /\
     tes_sbuf st_t "y" 1%nat 0%nat = 70%Z) /\
  (exists st_n,
     eval_nki_stmt
       (fun nm => if String.eqb nm "y" then Some (mk_nki_buf_meta 2%nat 2%nat TileF32) else None)
       witness_hw_ops st0
       (NsActivation (nki_var_ref "y") (nki_var_ref "x")
          NkiActExp (Some (NsvTensor (nki_var_ref "sc"))))
       st_n /\
     tes_sbuf st_n "y" 0%nat 0%nat = 30%Z /\
     tes_sbuf st_n "y" 1%nat 0%nat = 70%Z).
Proof.
  intro st0.
  set (g_exp := fun r (_ : nat) => if Nat.eqb r 0%nat then 30%Z else 70%Z).
  split.
  - eexists. repeat split.
    + eapply EvalElemLut with (g_out := g_exp).
      * reflexivity.
      * reflexivity.
      * intros r c Hr Hc. destruct r; reflexivity.
      * reflexivity.
    + reflexivity.
    + reflexivity.
  - eexists. repeat split.
    + eapply EvalNkiActivation with (g_out := g_exp).
      * reflexivity.
      * reflexivity.
      * intros r c Hr Hc. destruct r; reflexivity.
      * reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

(** 8b. T5(b) fusion regressions: SBUF [TscRef] & const scales, both in-place and out-of-place,
    plus negative controls and end-to-end compilation on Trainium NKI. *)
Definition tp_nki_t5b_sbuf_scale_inplace : tile_program :=
  mk_tile_program "nki_t5b_sbuf_scale_inplace" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_in 1%nat "S" 128%nat 1%nat TileF32;
      hbm_decl_out 2%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"; "S"] ["Y"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "delta" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "a_sbuf" 128%nat [1%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "delta") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsHbmLoad (tile_var_ref 1%nat "a_sbuf") (hbm_var_ref 1%nat "S") 128%nat 1%nat false;
      TsElemScalar (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
        TileBinMul (TscRef (tile_var_ref 1%nat "a_sbuf")) None false (Some (128%nat, 128%nat));
      TsElemLut (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
        TileLutExp None None false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 2%nat "Y") (tile_var_ref 0%nat "delta") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem wave1_t5b_fusion_regressions :
  let sc_sbuf := TscRef (tile_var_ref 1%nat "a_sbuf") in
  let sc_const := TscRatio 1%Z 2%Z in
  let s_mul_in := TsElemScalar (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
                    TileBinMul sc_sbuf None false (Some (128%nat, 128%nat)) in
  let s_exp_in := TsElemLut (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
                    TileLutExp None None false (Some (128%nat, 128%nat)) in
  let s_mul_out := TsElemScalar (tile_var_ref 3%nat "tmp") (tile_var_ref 0%nat "delta")
                     TileBinMul sc_sbuf None false (Some (128%nat, 128%nat)) in
  let s_exp_out := TsElemLut (tile_var_ref 2%nat "out") (tile_var_ref 3%nat "tmp")
                     TileLutExp None None false (Some (128%nat, 128%nat)) in
  let live_delta := [TsHbmStore (hbm_var_ref 2%nat "Y") (tile_var_ref 0%nat "delta") 128%nat 128%nat] in
  let live_tmp := [TsHbmStore (hbm_var_ref 2%nat "Y") (tile_var_ref 3%nat "tmp") 128%nat 128%nat] in
  (* In-place SBUF scale fuses even when [delta] is live afterwards; [opt_elim = None] *)
  try_fuse_pair TilePolicyBounded true true live_delta s_mul_in s_exp_in =
    Some (TsElemLut (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
            TileLutExp (Some sc_sbuf) None false (Some (128%nat, 128%nat)), None) /\
  (* Out-of-place SBUF scale fuses when [tmp] is dead; [opt_elim = Some "tmp"] *)
  try_fuse_pair TilePolicyBounded true true [] s_mul_out s_exp_out =
    Some (TsElemLut (tile_var_ref 2%nat "out") (tile_var_ref 0%nat "delta")
            TileLutExp (Some sc_sbuf) None false (Some (128%nat, 128%nat)), Some "tmp") /\
  (* In-place const scale also fuses *)
  try_fuse_pair TilePolicyBounded true true live_delta
    (TsElemScalar (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
       TileBinMul sc_const None false (Some (128%nat, 128%nat))) s_exp_in =
    Some (TsElemLut (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
            TileLutExp (Some sc_const) None false (Some (128%nat, 128%nat)), None) /\
  (* Negative controls: exact policy, allow_exp_scale=false, live out-of-place tmp, self-scale *)
  try_fuse_pair TilePolicyExact true true live_delta s_mul_in s_exp_in = None /\
  try_fuse_pair TilePolicyBounded true false live_delta s_mul_in s_exp_in = None /\
  try_fuse_pair TilePolicyBounded true true live_tmp s_mul_out s_exp_out = None /\
  try_fuse_pair TilePolicyBounded true true []
    (TsElemScalar (tile_var_ref 0%nat "delta") (tile_var_ref 0%nat "delta")
       TileBinMul (TscRef (tile_var_ref 0%nat "delta")) None false (Some (128%nat, 128%nat)))
    s_exp_in = None /\
  (* End-to-end: pass fuses in-place SBUF scale and compiles cleanly on nc_v2 *)
  let tp_opt :=
    mk_tile_program "nki_t5b_sbuf_scale_inplace" "nc_v2"
      (tp_hbm_decls tp_nki_t5b_sbuf_scale_inplace)
      (tp_param_names tp_nki_t5b_sbuf_scale_inplace)
      (tp_return_names tp_nki_t5b_sbuf_scale_inplace)
      (tp_arg_bufs tp_nki_t5b_sbuf_scale_inplace)
      (tp_written_bufs tp_nki_t5b_sbuf_scale_inplace)
      (tp_discarded_bufs tp_nki_t5b_sbuf_scale_inplace)
      1%Z false
      (pass_local_isa_fusion_stmts_cfg TilePolicyBounded true true
         (tp_body tp_nki_t5b_sbuf_scale_inplace)) in
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_opt)
    = Some ("neuron-nki", "bounded", 1%Z, ["trn_activation_conformance"]).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** 8c. Sliced [TsTranspose] directly on 2D-sliced SBUF [src] (zero extra [tensor_copy]!). *)
Definition tp_nki_sliced_transpose : tile_program :=
  mk_tile_program "nki_sliced_transpose" "nc_v2"
    [ hbm_decl_in 0%nat "P" 128%nat 256%nat TileBF16;
      hbm_decl_out 1%nat "PT" 128%nat 256%nat TileBF16 ]
    ["P"] ["PT"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "p_bf" 128%nat [256%nat] TileBF16 false;
      TsAllocTile 1%nat "pt_bf" 128%nat [128%nat] TileBF16 false;
      TsHbmLoad (tile_var_ref 0%nat "p_bf") (hbm_var_ref 0%nat "P") 128%nat 256%nat false;
      TsFor "j" (TixConst 0%Z) (TixConst 2%Z) (TixConst 1%Z) TlkSequential
        [ TsTranspose 0%Z "t_psum_0"
            (tile_var_ref 1%nat "pt_bf")
            (mk_tile_ref (TbrTile 0%nat "p_bf")
               [TisRange (TixConst 0%Z) (TixConst 128%Z);
                TisRange (TixMul (TixVar "j") (TixConst 128%Z))
                         (TixMul (TixAdd (TixVar "j") (TixConst 1%Z)) (TixConst 128%Z))])
            128%nat 128%nat TileBF16 false;
          TsHbmStore
            (ref_hbm_slice_2d 1%nat "PT" (TixConst 0%Z) (TixConst 128%Z)
               (TixMul (TixVar "j") (TixConst 128%Z))
               (TixMul (TixAdd (TixVar "j") (TixConst 1%Z)) (TixConst 128%Z)))
            (tile_var_ref 1%nat "pt_bf") 128%nat 128%nat ];
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_nki_sliced_transpose_bad_dt : tile_program :=
  mk_tile_program "nki_sliced_transpose_bad_dt" "nc_v2"
    [ hbm_decl_in 0%nat "P" 128%nat 256%nat TileF32;
      hbm_decl_out 1%nat "PT" 128%nat 128%nat TileBF16 ]
    ["P"] ["PT"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "p_f32" 128%nat [256%nat] TileF32 false;
      TsAllocTile 1%nat "pt_bf" 128%nat [128%nat] TileBF16 false;
      TsHbmLoad (tile_var_ref 0%nat "p_f32") (hbm_var_ref 0%nat "P") 128%nat 256%nat false;
      TsTranspose 0%Z "t_psum_0"
        (tile_var_ref 1%nat "pt_bf")
        (mk_tile_ref (TbrTile 0%nat "p_f32")
           [TisRange (TixConst 0%Z) (TixConst 128%Z);
            TisRange (TixConst 0%Z) (TixConst 128%Z)])
        128%nat 128%nat TileBF16 false;
      TsHbmStore (hbm_var_ref 1%nat "PT") (tile_var_ref 1%nat "pt_bf") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem wave1_sliced_transpose_regressions :
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_nki_sliced_transpose)
    = Some ("neuron-nki", "bounded", 1%Z, []) /\
  artifact_summary (alloc_and_compile "nc_v3" (trn2_default_target "dev") TilePolicyBounded tp_nki_sliced_transpose)
    = Some ("neuron-nki", "bounded", 1%Z, []) /\
  (* Negative control: sliced src with mismatched dtype rejected by metadata check *)
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_nki_sliced_transpose_bad_dt = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** 8d. TPU Multi-Semaphore Async DMA Pipelining Regressions:
    - Batched multi-semaphore loads ([sem 0, 1]) in [tp_mos_gemm_kloop],
    - 2-stage double-buffered ping-pong GEMM ([sem 0..3], affine [%k + 128])
      overlapping stage-1 DMA ([a1, b1]) with stage-0 MXU ([a0 @ b0]),
    - SDPA-style K+V overlap sinking [MsWaitDma 1] for [V] past [XLU transpose(K)]
      and [MXU Q @ K^T] directly before [P @ V]. *)
Definition tp_mos_gemm_double_buf : tile_program :=
  mk_tile_program "mos_gemm_double_buf" "tpu_v5e"
    [ hbm_decl_in 0%nat "A" 128%nat 512%nat TileBF16;
      hbm_decl_in 1%nat "B" 512%nat 128%nat TileBF16;
      hbm_decl_out 2%nat "C" 128%nat 128%nat TileF32 ]
    ["A"; "B"] ["C"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "a0" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 1%nat "b0" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 2%nat "a1" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 3%nat "b1" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 4%nat "c_v" 128%nat [128%nat] TileF32 true;
      TsFor "k" (TixConst 0%Z) (TixConst 512%Z) (TixConst 256%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 0%nat "a0")
            (ref_hbm_slice_2d 0%nat "A" (TixConst 0%Z) (TixConst 128%Z)
               (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 1%nat "b0")
            (ref_hbm_slice_2d 1%nat "B" (TixVar "k") (TixAdd (TixVar "k") (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 2%nat "a1")
            (ref_hbm_slice_2d 0%nat "A" (TixConst 0%Z) (TixConst 128%Z)
               (TixAdd (TixVar "k") (TixConst 128%Z))
               (TixAdd (TixAdd (TixVar "k") (TixConst 128%Z)) (TixConst 128%Z)))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 3%nat "b1")
            (ref_hbm_slice_2d 1%nat "B"
               (TixAdd (TixVar "k") (TixConst 128%Z))
               (TixAdd (TixAdd (TixVar "k") (TixConst 128%Z)) (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsContraction 0%Z (tile_var_ref 4%nat "c_v")
            (tile_var_ref 0%nat "a0") (tile_var_ref 1%nat "b0")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "k") false;
          TsContraction 0%Z (tile_var_ref 4%nat "c_v")
            (tile_var_ref 2%nat "a1") (tile_var_ref 3%nat "b1")
            128%nat 128%nat 128%nat TileBF16 TamAccum false ];
      TsHbmStore
        (ref_hbm_slice_2d 2%nat "C" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 4%nat "c_v") 128%nat 128%nat;
      TsFreeTile 4%nat; TsFreeTile 3%nat; TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_mos_sdpa_kv_overlap : tile_program :=
  mk_tile_program "mos_sdpa_kv_overlap" "tpu_v5e"
    [ hbm_decl_in 0%nat "Q" 128%nat 128%nat TileBF16;
      hbm_decl_in 1%nat "K" 256%nat 128%nat TileBF16;
      hbm_decl_in 2%nat "V" 256%nat 128%nat TileBF16;
      hbm_decl_out 3%nat "O" 128%nat 128%nat TileF32 ]
    ["Q"; "K"; "V"] ["O"] [0%nat; 1%nat; 2%nat; 3%nat] [3%nat] [] 1%Z false
    [ TsAllocTile 0%nat "q_v" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 1%nat "k_v" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 2%nat "kt_v" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 3%nat "v_v" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 4%nat "s_v" 128%nat [128%nat] TileF32 true;
      TsAllocTile 5%nat "p_v" 128%nat [128%nat] TileBF16 true;
      TsAllocTile 6%nat "o_v" 128%nat [128%nat] TileF32 true;
      TsHbmLoad (tile_var_ref 0%nat "q_v")
        (ref_hbm_slice_2d 0%nat "Q" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        128%nat 128%nat false;
      TsFor "j" (TixConst 0%Z) (TixConst 256%Z) (TixConst 128%Z) TlkReduce
        [ TsHbmLoad (tile_var_ref 1%nat "k_v")
            (ref_hbm_slice_2d 1%nat "K" (TixVar "j") (TixAdd (TixVar "j") (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsHbmLoad (tile_var_ref 3%nat "v_v")
            (ref_hbm_slice_2d 2%nat "V" (TixVar "j") (TixAdd (TixVar "j") (TixConst 128%Z))
               (TixConst 0%Z) (TixConst 128%Z))
            128%nat 128%nat false;
          TsTranspose 0%Z "t_kt" (tile_var_ref 2%nat "kt_v") (tile_var_ref 1%nat "k_v")
            128%nat 128%nat TileBF16 true;
          TsContraction 0%Z (tile_var_ref 4%nat "s_v")
            (tile_var_ref 0%nat "q_v") (tile_var_ref 2%nat "kt_v")
            128%nat 128%nat 128%nat TileBF16 TamOverwrite false;
          TsElemUnaryExact (tile_var_ref 5%nat "p_v") (tile_var_ref 4%nat "s_v")
            (TileUnaryCast TileBF16) false (Some (128%nat, 128%nat));
          TsContraction 0%Z (tile_var_ref 6%nat "o_v")
            (tile_var_ref 5%nat "p_v") (tile_var_ref 3%nat "v_v")
            128%nat 128%nat 128%nat TileBF16 (TamOnLoopIv "j") false ];
      TsHbmStore
        (ref_hbm_slice_2d 3%nat "O" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 128%Z))
        (tile_var_ref 6%nat "o_v") 128%nat 128%nat;
      TsFreeTile 6%nat; TsFreeTile 5%nat; TsFreeTile 4%nat; TsFreeTile 3%nat;
      TsFreeTile 2%nat; TsFreeTile 1%nat; TsFreeTile 0%nat ].

Fixpoint mosaic_stmt_tag (s : mosaic_stmt) {struct s} : list string :=
  let fix go (xs : list mosaic_stmt) {struct xs} : list string :=
    match xs with [] => [] | hd :: tl => mosaic_stmt_tag hd ++ go tl end in
  match s with
  | MsEnqueueDma sem _ _ _ _ _ _ _ _ => [("enq:" ++ normalized_decimal sem)%string]
  | MsWaitDma sem => [("wait:" ++ normalized_decimal sem)%string]
  | MsMatmul _ _ _ lv rv _ _ _ _ _ => [("mm:" ++ lv ++ "*" ++ rv)%string]
  | MsXluTranspose _ _ sv _ _ _ => [("xlu:" ++ sv)%string]
  | MsVpuUnary _ _ _ _ _ _ _ => ["vpu_u"%string]
  | MsFor iv _ _ _ body => ("for:" ++ iv)%string :: go body
  | _ => []
  end.

Definition mosaic_stmt_tags (xs : list mosaic_stmt) : list string :=
  flat_map mosaic_stmt_tag xs.

Definition lowered_mosaic_tags (arch : string) (tp : tile_program) : option (list string) :=
  match allocate_tile_program arch tp with
  | Some (PlTpu mpl) =>
      match lower_tile_program_to_mosaic TpuV5e tp mpl with
      | Some mk => Some (mosaic_stmt_tags (mk_body mk))
      | None => None
      end
  | _ => None
  end.

Theorem wave1_tpu_multi_sem_async_dma_regressions :
  (* End-to-end compilation on both v5e and v6e *)
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_gemm_double_buf)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyBounded tp_mos_gemm_double_buf)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_sdpa_kv_overlap)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyBounded tp_mos_sdpa_kv_overlap)
    = Some ("mosaic-tpu", "bounded", 1%Z, ["tpu_mxu_bf16_conformance"]) /\
  (* Verify double-buffered schedule overlaps stage-1 DMAs (sem 2,3) across stage-0 matmul (a0*b0)! *)
  lowered_mosaic_tags "tpu_v5e" tp_mos_gemm_double_buf =
    Some ["for:k";
          "enq:0"; "enq:1"; "enq:2"; "enq:3";
          "wait:0"; "wait:1"; "mm:a0*b0";
          "wait:2"; "wait:3"; "mm:a1*b1";
          "enq:4"; "wait:4"] /\
  (* Verify SDPA K+V overlap sinks wait:2 (V) past xlu(k_v), mm(q_v*kt_v), and vpu_u right before mm(p_v*v_v)! *)
  lowered_mosaic_tags "tpu_v5e" tp_mos_sdpa_kv_overlap =
    Some ["enq:0"; "wait:0";
          "for:j";
          "enq:1"; "enq:2";
          "wait:1"; "xlu:k_v"; "mm:q_v*kt_v"; "vpu_u";
          "wait:2"; "mm:p_v*v_v";
          "enq:3"; "wait:3"].
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** ** 9. Hardening Regressions: Vector-Engine & Sliced [TsTranspose], [TsElemLut] FP32 Scale,
          and TPU Async-DMA Wait Multiplicity & Hazard-Freedom *)

Definition tp_nki_transpose_ve (p f : nat) : tile_program :=
  mk_tile_program "nki_transpose_ve" "nc_v2"
    [ hbm_decl_in 0%nat "X" p f TileF32;
      hbm_decl_out 1%nat "Y" f p TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" p [f] TileF32 false;
      TsAllocTile 1%nat "y_s" f [p] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") p f false;
      TsTranspose 0%Z "t_ve" (tile_var_ref 1%nat "y_s") (tile_var_ref 0%nat "x_s")
        p f TileF32 true;
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 1%nat "y_s") f p;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Definition tp_nki_lut_scale_bf16_bad : tile_program :=
  mk_tile_program "nki_lut_scale_bf16_bad" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_in 1%nat "S" 128%nat 1%nat TileBF16;
      hbm_decl_out 2%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"; "S"] ["Y"] [0%nat; 1%nat; 2%nat] [2%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsAllocTile 1%nat "s_bf" 128%nat [1%nat] TileBF16 false;
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsHbmLoad (tile_var_ref 1%nat "s_bf") (hbm_var_ref 1%nat "S") 128%nat 1%nat false;
      TsElemLut (tile_var_ref 0%nat "x_s") (tile_var_ref 0%nat "x_s")
        TileLutExp (Some (TscRef (tile_var_ref 1%nat "s_bf"))) None false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 2%nat "Y") (tile_var_ref 0%nat "x_s") 128%nat 128%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

(** 9a. Vector-engine [TsTranspose] tile-size limits (<= 32x32) and sliced [TsTranspose]
        extent/bounds/dst-shape/dtype validation. *)
Theorem pr6_transpose_validation_regressions :
  let meta_ve64 : nki_buf_meta_env := fun nm =>
    if String.eqb nm "src" then Some (mk_nki_buf_meta 64%nat 64%nat TileF32)
    else if String.eqb nm "dst" then Some (mk_nki_buf_meta 64%nat 64%nat TileF32)
    else None in
  let meta_ve32 : nki_buf_meta_env := fun nm =>
    if String.eqb nm "src" then Some (mk_nki_buf_meta 32%nat 32%nat TileF32)
    else if String.eqb nm "dst" then Some (mk_nki_buf_meta 32%nat 32%nat TileF32)
    else None in
  let meta_sl : nki_buf_meta_env := fun nm =>
    if String.eqb nm "src_wide" then Some (mk_nki_buf_meta 128%nat 256%nat TileBF16)
    else if String.eqb nm "dst_128_128" then Some (mk_nki_buf_meta 128%nat 128%nat TileBF16)
    else if String.eqb nm "dst_128_64" then Some (mk_nki_buf_meta 128%nat 64%nat TileBF16)
    else if String.eqb nm "dst_f32" then Some (mk_nki_buf_meta 128%nat 128%nat TileF32)
    else if String.eqb nm "dst_3d" then Some (mk_nki_buf_meta 64%nat 256%nat TileBF16)
    else None in
  (* Vector-engine (bit_exact=true): 64x64 REJECTED, 32x32 ACCEPTED *)
  tile_stmt_nki_meta_okb meta_ve64
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst") (tile_var_ref 0%nat "src")
       64%nat 64%nat TileF32 true) = false /\
  tile_stmt_nki_meta_okb meta_ve32
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst") (tile_var_ref 0%nat "src")
       32%nat 32%nat TileF32 true) = true /\
  (* End-to-end compilation: 64x64 bit_exact REJECTED, 32x32 bit_exact ACCEPTED *)
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact (tp_nki_transpose_ve 64%nat 64%nat) = None /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact (tp_nki_transpose_ve 32%nat 32%nat))
    = Some ("neuron-nki", "exact", 1%Z, []) /\
  (* Sliced src [0:128, 0:64] declared as 128x128 REJECTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_128")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 0%Z) (TixConst 64%Z)])
       128%nat 128%nat TileBF16 false) = false /\
  (* Out-of-bounds constant slice [0:128, 192:320] on (128, 256) REJECTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_128")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 192%Z) (TixConst 320%Z)])
       128%nat 128%nat TileBF16 false) = false /\
  (* Wrong dst shape: src [0:64, 0:128] (64x128) into dst (128x128) REJECTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_128")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 64%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       64%nat 128%nat TileBF16 false) = false /\
  (* Wrong dst dtype: TileF32 dst for TileBF16 transpose REJECTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_f32")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       128%nat 128%nat TileBF16 false) = false /\
  (* Valid matching (128, 128) constant & affine slices ACCEPTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_128")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       128%nat 128%nat TileBF16 false) = true /\
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_128")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixMul (TixVar "j") (TixConst 128%Z))
                    (TixAdd (TixMul (TixVar "j") (TixConst 128%Z)) (TixConst 128%Z))])
       128%nat 128%nat TileBF16 false) = true /\
  (* Valid matching (64, 128) slice into (128, 64) dst ACCEPTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp" (tile_var_ref 1%nat "dst_128_64")
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 64%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       64%nat 128%nat TileBF16 false) = true /\
  (* 3D mid-indexed dst: in-bounds mid=1 ACCEPTED, out-of-bounds mid=2 REJECTED *)
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp"
       (mk_tile_ref (TbrTile 2%nat "dst_3d")
          [TisRange (TixConst 0%Z) (TixConst 64%Z);
           TisIndex (TixConst 1%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 0%Z) (TixConst 64%Z)])
       128%nat 64%nat TileBF16 false) = true /\
  tile_stmt_nki_meta_okb meta_sl
    (TsTranspose 0%Z "tp"
       (mk_tile_ref (TbrTile 2%nat "dst_3d")
          [TisRange (TixConst 0%Z) (TixConst 64%Z);
           TisIndex (TixConst 2%Z);
           TisRange (TixConst 0%Z) (TixConst 128%Z)])
       (mk_tile_ref (TbrTile 0%nat "src_wide")
          [TisRange (TixConst 0%Z) (TixConst 128%Z);
           TisRange (TixConst 0%Z) (TixConst 64%Z)])
       128%nat 64%nat TileBF16 false) = false.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** 9b. [TsElemLut] tensor [scale] must be [(p, 1)] [TileF32] on Trainium NKI. *)
Theorem pr6_elem_lut_scale_validation_regressions :
  let meta_sc : nki_buf_meta_env := fun nm =>
    if String.eqb nm "dst" then Some (mk_nki_buf_meta 128%nat 64%nat TileF32)
    else if String.eqb nm "src" then Some (mk_nki_buf_meta 128%nat 64%nat TileF32)
    else if String.eqb nm "sc_bf16" then Some (mk_nki_buf_meta 128%nat 1%nat TileBF16)
    else if String.eqb nm "sc_wide" then Some (mk_nki_buf_meta 128%nat 2%nat TileF32)
    else if String.eqb nm "sc_short" then Some (mk_nki_buf_meta 64%nat 1%nat TileF32)
    else if String.eqb nm "sc_ok" then Some (mk_nki_buf_meta 128%nat 1%nat TileF32)
    else None in
  (* BF16 scale REJECTED *)
  tile_stmt_nki_meta_okb meta_sc
    (TsElemLut (tile_var_ref 0%nat "dst") (tile_var_ref 1%nat "src")
       TileLutExp (Some (TscRef (tile_var_ref 2%nat "sc_bf16"))) None false (Some (128%nat, 64%nat))) = false /\
  (* Wrong shape (128, 2) REJECTED *)
  tile_stmt_nki_meta_okb meta_sc
    (TsElemLut (tile_var_ref 0%nat "dst") (tile_var_ref 1%nat "src")
       TileLutExp (Some (TscRef (tile_var_ref 3%nat "sc_wide"))) None false (Some (128%nat, 64%nat))) = false /\
  (* Wrong partition dim (64, 1) REJECTED *)
  tile_stmt_nki_meta_okb meta_sc
    (TsElemLut (tile_var_ref 0%nat "dst") (tile_var_ref 1%nat "src")
       TileLutExp (Some (TscRef (tile_var_ref 4%nat "sc_short"))) None false (Some (128%nat, 64%nat))) = false /\
  (* Matching (128, 1) TileF32 scale ACCEPTED *)
  tile_stmt_nki_meta_okb meta_sc
    (TsElemLut (tile_var_ref 0%nat "dst") (tile_var_ref 1%nat "src")
       TileLutExp (Some (TscRef (tile_var_ref 5%nat "sc_ok"))) None false (Some (128%nat, 64%nat))) = true /\
  (* Matching 2D-sliced (128, 1) TileF32 scale ACCEPTED *)
  tile_stmt_nki_meta_okb meta_sc
    (TsElemLut (tile_var_ref 0%nat "dst") (tile_var_ref 1%nat "src")
       TileLutExp
       (Some (TscRef (mk_tile_ref (TbrTile 3%nat "sc_wide")
                        [TisRange (TixConst 0%Z) (TixConst 128%Z);
                         TisRange (TixConst 0%Z) (TixConst 1%Z)])))
       None false (Some (128%nat, 64%nat))) = true /\
  (* End-to-end compilation rejects BF16 TscRef scale on TsElemLut *)
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyBounded tp_nki_lut_scale_bf16_bad = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** 9c. TPU Async DMA duplicate-wait preservation, non-vacuity, and hazard-freedom witness. *)
Theorem pr6_tpu_async_dma_duplicate_wait_preserved :
  let enq0 := MsEnqueueDma 0%Z 0%nat 32768%Z "A" [MidxConst 0%Z; MidxConst 0%Z]
                "a0" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat in
  let enq1 := MsEnqueueDma 1%Z 1%nat 32768%Z "B" [MidxConst 0%Z; MidxConst 0%Z]
                "b0" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat in
  let dup_ast := [enq0; MsWaitDma 0%Z; MsWaitDma 0%Z] in
  let multi_dup := [enq0; MsWaitDma 0%Z; enq1; MsWaitDma 1%Z; MsWaitDma 0%Z] in
  (* Duplicate MsWaitDma 0 is NOT silently erased! *)
  mosaic_pipeline_dma_stmts dup_ast = [enq0; MsWaitDma 0%Z; MsWaitDma 0%Z] /\
  mosaic_count_waits_sem 0%Z (mosaic_pipeline_dma_stmts dup_ast) = 2%nat /\
  (* Standalone wait flushes pending waits first, preserving exact multiplicity *)
  mosaic_pipeline_dma_stmts multi_dup = [enq0; enq1; MsWaitDma 0%Z; MsWaitDma 1%Z; MsWaitDma 0%Z] /\
  (* Invalid double-wait AST remains rejected by TPU DMA lifecycle checker *)
  let buf0 := {| tvb_byte_start := 0%Z; tvb_byte_len := 32768%Z |} in
  mosaic_dma_run_stmts (tpu_vmem_bytes_limit TpuV5e)
    (mosaic_pipeline_dma_stmts
       [MsVmemAlloc 0%nat "a0" [128%nat; 128%nat] MosBf16 buf0 false;
        enq0; MsWaitDma 0%Z; MsWaitDma 0%Z;
        MsVmemFree 0%nat])
    tpu_dma_init = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Definition lower_mosaic_allocated (arch : string) (gen : tpu_gen) (tp : tile_program)
    : option mosaic_kernel :=
  match allocate_tile_program arch tp with
  | Some (PlTpu mpl) => lower_tile_program_to_mosaic gen tp mpl
  | _ => None
  end.

Theorem pr6_tpu_async_dma_safe_witness :
  let enq0 := MsEnqueueDma 0%Z 0%nat 32768%Z "A" [MidxConst 0%Z; MidxConst 0%Z]
                "a0" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat in
  let enq1 := MsEnqueueDma 1%Z 1%nat 32768%Z "B" [MidxConst 0%Z; MidxConst 0%Z]
                "b0" [MidxConst 0%Z; MidxConst 0%Z] 128%nat 128%nat in
  let mm := MsMatmul 0%nat 1%nat 2%nat "a0" "b0" "c0" 128%nat 128%nat 128%nat MaccFalse in
  (* Positive witness via [mosaic_pipeline_dma_stmts_async_safe] *)
  mosaic_async_dma_safe_stmts []
    (mosaic_pipeline_dma_stmts [enq0; MsWaitDma 0%Z; enq1; MsWaitDma 1%Z; mm]) /\
  (* End-to-end witness via [lower_tile_program_to_mosaic_async_safe] on double-buffered GEMM *)
  (exists mk,
     lower_mosaic_allocated "tpu_v5e" TpuV5e tp_mos_gemm_double_buf = Some mk /\
     mosaic_async_dma_safe_stmts [] (mk_body mk)) /\
  (* Non-vacuity: leaked DMA, VMEM race, and double wait are all REFUTED by [mosaic_async_dma_safe_stmts] *)
  ~ mosaic_async_dma_safe_stmts [] [enq0] /\
  ~ mosaic_async_dma_safe_stmts [] [enq0; mm; MsWaitDma 0%Z] /\
  ~ mosaic_async_dma_safe_stmts [] [enq0; MsWaitDma 0%Z; MsWaitDma 0%Z].
Proof.
  intros enq0 enq1 mm. repeat split.
  - apply mosaic_pipeline_dma_stmts_async_safe.
    apply MdpDmaPair. apply MdpDmaPair. apply MdpAtomic; [exact I | apply MdpNil].
  - assert (Hok : match lower_mosaic_allocated "tpu_v5e" TpuV5e tp_mos_gemm_double_buf with
                    | Some _ => true
                    | None => false
                    end = true) by (vm_compute; reflexivity).
    destruct (lower_mosaic_allocated "tpu_v5e" TpuV5e tp_mos_gemm_double_buf) as [mk|] eqn:Hlow;
      [|discriminate Hok].
    exists mk. split; [reflexivity|].
    unfold lower_mosaic_allocated in Hlow.
    destruct (allocate_tile_program "tpu_v5e" tp_mos_gemm_double_buf) as [[|mpl]|]; try discriminate.
    eapply lower_tile_program_to_mosaic_async_safe; exact Hlow.
  - intro H. inversion H; subst; try contradiction.
    lazymatch goal with | H' : mosaic_async_dma_safe_stmts _ [] |- _ => inversion H' end.
  - intro H. inversion H; subst; try contradiction.
    lazymatch goal with
    | H' : mosaic_async_dma_safe_stmts _ (mm :: _) |- _ =>
        cbn [app] in H'; inversion H'; subst; try contradiction
    end.
    lazymatch goal with
    | H' : Forall _ (_ :: _) |- _ => inversion H'; subst
    end.
    lazymatch goal with
    | H' : mos_pending_conflicts_stmt _ _ = false |- _ => cbn in H'; discriminate
    end.
  - intro H. inversion H; subst; try contradiction.
    lazymatch goal with
    | H' : mosaic_async_dma_safe_stmts _ (MsWaitDma _ :: _) |- _ =>
        cbn [app] in H'; inversion H'; subst; try contradiction
    end.
    lazymatch goal with
    | Heq : (?pre ++ _ :: ?post)%list = [_],
      H2 : mosaic_async_dma_safe_stmts (?pre ++ ?post) [MsWaitDma _] |- _ =>
        destruct pre as [|p0 pr]; [|destruct pr; discriminate];
        cbn [app] in Heq, H2; injection Heq as _ Hpost; subst post;
        inversion H2; subst; try contradiction;
        lazymatch goal with
        | Heq2 : (?pre2 ++ _ :: _)%list = [] |- _ => destruct pre2; discriminate
        end
    end.
Qed.

(** ** 10. PR 6 Layer-1/Layer-2 Semantics & Allocator Hardening Regressions (Fixes 1-5) *)

(** *** 10a. Fix 1: [EvalNkiHbmAlloc] Fresh Contents & Write-Only Output HBM Enforcement *)

(** Miscompiled in-place kernel: declares ["X"] as [thd_is_output = true] (so [NsHbmAlloc]
    overwrites ["X"] with fresh uninitialized memory) AND reads ["X"] via [TsHbmLoad]. *)
Definition tp_nki_read_alloc_hbm_bad : tile_program :=
  mk_tile_program "nki_read_alloc_hbm_bad" "nc_v2"
    [ hbm_decl_out 0%nat "X" 128%nat 128%nat TileF32 ]
    [] ["X"] [0%nat] [0%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsElemScalar (tile_var_ref 0%nat "x_s") (tile_var_ref 0%nat "x_s")
        TileBinAdd (TscInt 1%Z) None false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 0%nat "X") (tile_var_ref 0%nat "x_s") 128%nat 128%nat;
      TsFreeTile 0%nat ].

(** Caller-provided output parameter: ["Y"] has [thd_is_output = true] AND
    appears in [tp_param_names], so NO [NsHbmAlloc] is emitted. *)
Definition tp_nki_caller_out_param_ok : tile_program :=
  mk_tile_program "nki_caller_out_param_ok" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"; "Y"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    (tp_body tp_nki_elemwise_exact).

(** Non-output HBM buffer ["X"] dropped from [tp_param_names]. *)
Definition tp_nki_missing_param_bad : tile_program :=
  mk_tile_program "nki_missing_param_bad" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    [] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    (tp_body tp_nki_elemwise_exact).

(** Genuine in-place read-write NKI kernel: ["hbm_0"] has [thd_is_output = true]
    (so it stays in [tp_written_hbm_names] for write-set containment), appears in
    BOTH [tp_param_names] AND [tp_return_names], and is both loaded and stored.
    Must compile cleanly with ZERO [NsHbmAlloc] statements. *)
Definition tp_nki_inplace_rw_out_body : list tile_stmt :=
  [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
    TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "hbm_0") 128%nat 128%nat false;
    TsElemScalar (tile_var_ref 0%nat "x_s") (tile_var_ref 0%nat "x_s")
      TileBinAdd (TscInt 1%Z) None false (Some (128%nat, 128%nat));
    TsHbmStore (hbm_var_ref 0%nat "hbm_0") (tile_var_ref 0%nat "x_s") 128%nat 128%nat;
    TsFreeTile 0%nat ].

Definition tp_nki_inplace_rw_out_ok : tile_program :=
  mk_tile_program "nki_inplace_rw_out_ok" "nc_v2"
    [ hbm_decl_out 0%nat "hbm_0" 128%nat 128%nat TileF32 ]
    ["hbm_0"] ["hbm_0"] [0%nat] [0%nat] [] 1%Z false
    tp_nki_inplace_rw_out_body.

(** Negative control: exact same read-write body and [thd_is_output = true] decl,
    but with [tp_param_names := []] -> ["hbm_0"] becomes a fresh allocation and
    MUST be REJECTED fail-closed by [tile_stmts_hbm_reads_disjointb]. *)
Definition tp_nki_inplace_rw_out_dropped_param_bad : tile_program :=
  mk_tile_program "nki_inplace_rw_out_dropped_param_bad" "nc_v2"
    [ hbm_decl_out 0%nat "hbm_0" 128%nat 128%nat TileF32 ]
    [] ["hbm_0"] [0%nat] [0%nat] [] 1%Z false
    tp_nki_inplace_rw_out_body.

(** Positive control: in-place parameter kernel with [thd_is_output = false]. *)
Definition tp_nki_inplace_param_ok : tile_program :=
  mk_tile_program "nki_inplace_param_ok" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32 ]
    ["X"] ["X"] [0%nat] [0%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsElemScalar (tile_var_ref 0%nat "x_s") (tile_var_ref 0%nat "x_s")
        TileBinAdd (TscInt 1%Z) None false (Some (128%nat, 128%nat));
      TsHbmStore (hbm_var_ref 0%nat "X") (tile_var_ref 0%nat "x_s") 128%nat 128%nat;
      TsFreeTile 0%nat ].

Fixpoint nki_stmt_has_hbm_allocb (st : nki_stmt) {struct st} : bool :=
  let fix go (xs : list nki_stmt) {struct xs} : bool :=
    match xs with
    | [] => false
    | s :: r => nki_stmt_has_hbm_allocb s || go r
    end in
  match st with
  | NsHbmAlloc _ _ _ _ => true
  | NsFor _ _ body => go body
  | NsIfGuard _ tb eb => go tb || go eb
  | _ => false
  end.

Definition nki_stmts_has_hbm_allocb (stmts : list nki_stmt) : bool :=
  existsb nki_stmt_has_hbm_allocb stmts.

Theorem pr6_fix1_hbm_alloc_write_only_regressions :
  (* Reading a freshly allocated output HBM buffer is REJECTED fail-closed *)
  tile_stmts_hbm_reads_disjointb
    (nki_hbm_alloc_names (tp_param_names tp_nki_read_alloc_hbm_bad)
       (tp_hbm_decls tp_nki_read_alloc_hbm_bad))
    (tp_body tp_nki_read_alloc_hbm_bad) = false /\
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_read_alloc_hbm_bad = None /\
  (* Non-output HBM buffer missing from params is REJECTED *)
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_missing_param_bad = None /\
  (* Layer 2 still rejects explicit NsHbmAlloc colliding with nk_params *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_nki_kernel "nki_alloc_param_collision" ["X"; "Y"] ["Y"] false 1%Z
       [ NsHbmAlloc "Y" [NixConst 128%Z; NixConst 128%Z] NkiF32 false ]) = None /\
  (* Caller-provided output parameter compiles cleanly with ZERO NsHbmAlloc *)
  nki_hbm_alloc_names (tp_param_names tp_nki_caller_out_param_ok)
    (tp_hbm_decls tp_nki_caller_out_param_ok) = [] /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_caller_out_param_ok)
    = Some ("neuron-nki", "exact", 1%Z, []) /\
  (* In-place read-write kernel (thd_is_output = true, in params & returns) compiles
     cleanly with ZERO NsHbmAlloc *)
  nki_hbm_alloc_names (tp_param_names tp_nki_inplace_rw_out_ok)
    (tp_hbm_decls tp_nki_inplace_rw_out_ok) = [] /\
  lower_output_hbm_decls_nki (tp_param_names tp_nki_inplace_rw_out_ok)
    (tp_hbm_decls tp_nki_inplace_rw_out_ok) = [] /\
  (match allocate_tile_program "nc_v2" tp_nki_inplace_rw_out_ok with
   | Some (PlTrn tpl) =>
       match lower_tile_program_to_nki TrnNCv2 tp_nki_inplace_rw_out_ok tpl with
       | Some nk => negb (nki_stmts_has_hbm_allocb (nk_body nk))
       | None => false
       end
   | _ => false
   end) = true /\
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_inplace_rw_out_ok)
    = Some ("neuron-nki", "exact", 1%Z, []) /\
  (* Same read-write body with tp_param_names := [] is REJECTED fail-closed *)
  nki_hbm_alloc_names (tp_param_names tp_nki_inplace_rw_out_dropped_param_bad)
    (tp_hbm_decls tp_nki_inplace_rw_out_dropped_param_bad) = ["hbm_0"] /\
  tile_stmts_hbm_reads_disjointb
    (nki_hbm_alloc_names (tp_param_names tp_nki_inplace_rw_out_dropped_param_bad)
       (tp_hbm_decls tp_nki_inplace_rw_out_dropped_param_bad))
    (tp_body tp_nki_inplace_rw_out_dropped_param_bad) = false /\
  alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact
    tp_nki_inplace_rw_out_dropped_param_bad = None /\
  (* Positive control with thd_is_output = false still compiles cleanly *)
  artifact_summary (alloc_and_compile "nc_v2" (trn1_default_target "dev") TilePolicyExact tp_nki_inplace_param_ok)
    = Some ("neuron-nki", "exact", 1%Z, []).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem pr6_fix1_eval_nki_hbm_alloc_fresh_witness :
  let st0 :=
    mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
      (fun _ _ _ => 7%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
      (fun _ => TileF32) (fun _ => []) in
  exists st1 st2,
    eval_nki_stmt (fun _ => None) witness_hw_ops st0
      (NsHbmAlloc "X" [NixConst 128%Z; NixConst 128%Z] NkiF32 false) st1 /\
    eval_nki_stmt (fun _ => None) witness_hw_ops st0
      (NsHbmAlloc "X" [NixConst 128%Z; NixConst 128%Z] NkiF32 false) st2 /\
    tes_hbm st1 "X" 0%nat 0%nat = 42%Z /\
    tes_hbm st2 "X" 0%nat 0%nat = 99%Z.
Proof.
  intro st0.
  exists (hbm_set st0 "X" (fun _ _ => 42%Z)), (hbm_set st0 "X" (fun _ _ => 99%Z)).
  split; [apply EvalNkiHbmAlloc | split; [apply EvalNkiHbmAlloc | split; reflexivity]].
Qed.

(** *** 10b. Fix 2: TPU Mosaic Broadcast Copy ([MsVpuUnary MunCopy]) & Zero [mhl_add_zero_bounded] *)

Definition tp_mos_fill_scalar_ref : tile_program :=
  mk_tile_program "mos_fill_scalar_ref" "tpu_v5e"
    [ hbm_decl_in 0%nat "S" 1%nat 1%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 64%nat TileF32 ]
    ["S"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "s_v" 1%nat [1%nat] TileF32 false;
      TsAllocTile 1%nat "y_v" 128%nat [64%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "s_v")
        (ref_hbm_slice_2d 0%nat "S" (TixConst 0%Z) (TixConst 1%Z) (TixConst 0%Z) (TixConst 1%Z))
        1%nat 1%nat false;
      TsFillScalar (tile_var_ref 1%nat "y_v") (TscRef (tile_var_ref 0%nat "s_v")) (Some (128%nat, 64%nat));
      TsHbmStore
        (ref_hbm_slice_2d 1%nat "Y" (TixConst 0%Z) (TixConst 128%Z) (TixConst 0%Z) (TixConst 64%Z))
        (tile_var_ref 1%nat "y_v") 128%nat 64%nat;
      TsFreeTile 1%nat; TsFreeTile 0%nat ].

Theorem pr6_fix2_mosaic_copy_broadcast_regressions :
  (* [TsBroadcastRow] lowers directly to single [MsVpuUnary MunCopy] (NO fill 0.0 + add!) *)
  lower_stmt_mos [] 0%Z
    (TsBroadcastRow (tile_var_ref 1%nat "y_v") (tile_var_ref 0%nat "w_v") 128%nat 64%nat TileF32)
    = Some ([MsVpuUnary 0%nat 1%nat "w_v" "y_v" MunCopy None (Some (128%nat, 64%nat))], 0%Z) /\
  (* [TsFillScalar (TscRef _)] lowers directly to single [MsVpuUnary MunCopy] *)
  lower_stmt_mos [] 0%Z
    (TsFillScalar (tile_var_ref 1%nat "y_v") (TscRef (tile_var_ref 0%nat "s_v")) (Some (128%nat, 64%nat)))
    = Some ([MsVpuUnary 0%nat 1%nat "s_v" "y_v" MunCopy None (Some (128%nat, 64%nat))], 0%Z) /\
  (* Both compile cleanly in EXACT and BOUNDED modes on v5e & v6e *)
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyExact tp_mos_fill_scalar_ref)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v6e" (tpu_v6e_default_target "dev") TilePolicyExact tp_mos_fill_scalar_ref)
    = Some ("mosaic-tpu", "exact", 1%Z, []) /\
  artifact_summary (alloc_and_compile "tpu_v5e" (tpu_v5e_default_target "dev") TilePolicyBounded tp_mos_fill_scalar_ref)
    = Some ("mosaic-tpu", "bounded", 1%Z, []).
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** Bit-exact IEEE-754 [-0.0] ([0x80000000 = 2147483648]) preservation under
    [EvalMosVpuUnary MunCopy] broadcast on REAL [tile_hw_exact_ieee]. *)
Theorem pr6_fix2_mosaic_copy_preserves_neg_zero_ieee :
  let neg0 : Z := 2147483648%Z in
  let shapes : mosaic_vmem_shape_env := fun nm =>
    if String.eqb nm "w_v" then Some (1%nat, 64%nat)
    else if String.eqb nm "y_v" then Some (128%nat, 64%nat)
    else None in
  let st0 :=
    sbuf_set
      (mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
         (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
         (fun _ => TileF32) (fun _ => []))
      "w_v" (fun _ _ => neg0) in
  exists st1,
    eval_mosaic_stmt (fun _ => true) shapes tile_hw_exact_ieee st0
      (MsVpuUnary 0%nat 1%nat "w_v" "y_v" MunCopy None (Some (128%nat, 64%nat))) st1 /\
    forall r c, (r < 128)%nat -> (c < 64)%nat -> tes_sbuf st1 "y_v" r c = neg0.
Proof.
  intros neg0 shapes st0.
  eexists. split.
  - eapply EvalMosVpuUnary with (g_out := fun _ _ => neg0).
    intros r c Hr Hc. reflexivity.
  - intros r c Hr Hc.
    unfold sbuf_set, grid_map_set, mosaic_write_window. cbn [tes_sbuf].
    rewrite String.eqb_refl, !Nat.add_0_l, (proj2 (Nat.ltb_lt r 128%nat) Hr),
            (proj2 (Nat.ltb_lt c 64%nat) Hc).
    reflexivity.
Qed.

(** *** 10c. Fix 3: 3D & 4D Buffer Leading Batch/Head Stride Non-Overlap *)

Theorem pr6_fix3_3d_batch_stride_disjoint_regressions :
  let d3 := mk_tile_hbm_decl 0%nat "T3"
              [TixConst 2%Z; TixConst 256%Z; TixConst 64%Z] [2%nat; 256%nat; 64%nat]
              TileF32 false false in
  hbm_decl_row_stride d3 = [256%nat] /\
  (* Batch 0 [0:128, 0:64] -> rows [0..127] *)
  slices_2d_window_strided [256%nat] 0%nat [(0%nat, 1%nat); (0%nat, 128%nat); (0%nat, 64%nat)]
    = (0%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* Batch 1 [0:128, 0:64] -> rows [256..383] (disjoint from Batch 0!) *)
  slices_2d_window_strided [256%nat] 0%nat [(1%nat, 1%nat); (0%nat, 128%nat); (0%nat, 64%nat)]
    = (256%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* Batch 0 second tile [128:256, 0:64] -> rows [128..255] *)
  slices_2d_window_strided [256%nat] 0%nat [(0%nat, 1%nat); (128%nat, 128%nat); (0%nat, 64%nat)]
    = (128%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* Batch 1 second tile [128:256, 0:64] -> rows [384..511] *)
  slices_2d_window_strided [256%nat] 0%nat [(1%nat, 1%nat); (128%nat, 128%nat); (0%nat, 64%nat)]
    = (384%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* End-to-end eval_ref_write/read & eval_nki_ref_write/read batch isolation *)
  let st0 :=
    mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
      (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
      (fun _ => TileF32) (hbm_row_strides_of_decls [d3]) in
  let r_b0 := mk_tile_ref (TbrHbm 0%nat "T3")
                [TisIndex (TixConst 0%Z);
                 TisRange (TixConst 0%Z) (TixConst 128%Z);
                 TisRange (TixConst 0%Z) (TixConst 64%Z)] in
  let r_b1 := mk_tile_ref (TbrHbm 0%nat "T3")
                [TisIndex (TixConst 1%Z);
                 TisRange (TixConst 0%Z) (TixConst 128%Z);
                 TisRange (TixConst 0%Z) (TixConst 64%Z)] in
  match eval_ref_write st0 r_b0 (Some (128%nat, 64%nat)) (fun _ _ => 111%Z) with
  | Some st1 =>
      match eval_ref_write st1 r_b1 (Some (128%nat, 64%nat)) (fun _ _ => 222%Z) with
      | Some st2 =>
          (tes_hbm st2 "T3" 0%nat 0%nat = 111%Z /\
           tes_hbm st2 "T3" 127%nat 63%nat = 111%Z /\
           tes_hbm st2 "T3" 256%nat 0%nat = 222%Z /\
           tes_hbm st2 "T3" 383%nat 63%nat = 222%Z /\
           match eval_ref_read st2 r_b0, eval_nki_ref_read NmsHbm st2 (lower_ref_nki r_b1) with
           | Some g0, Some g1 => g0 0%nat 0%nat = 111%Z /\ g1 0%nat 0%nat = 222%Z
           | _, _ => False
           end)
      | None => False
      end
  | None => False
  end.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

Theorem pr6_fix3b_4d_batch_head_stride_disjoint_regressions :
  let d4 := mk_tile_hbm_decl 0%nat "T4"
              [TixConst 2%Z; TixConst 4%Z; TixConst 256%Z; TixConst 64%Z]
              [2%nat; 4%nat; 256%nat; 64%nat] TileF32 false false in
  hbm_decl_row_stride d4 = [4%nat; 256%nat] /\
  (* (b=0, h=0, r=0:128, c=0:64) -> rows [0..127] *)
  slices_2d_window_strided [4%nat; 256%nat] 0%nat
    [(0%nat, 1%nat); (0%nat, 1%nat); (0%nat, 128%nat); (0%nat, 64%nat)]
    = (0%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* (b=0, h=1, r=0:128, c=0:64) -> rows [256..383] (disjoint from h=0!) *)
  slices_2d_window_strided [4%nat; 256%nat] 0%nat
    [(0%nat, 1%nat); (1%nat, 1%nat); (0%nat, 128%nat); (0%nat, 64%nat)]
    = (256%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* (b=1, h=0, r=0:128, c=0:64) -> rows [1024..1151] (disjoint from b=0!) *)
  slices_2d_window_strided [4%nat; 256%nat] 0%nat
    [(1%nat, 1%nat); (0%nat, 1%nat); (0%nat, 128%nat); (0%nat, 64%nat)]
    = (1024%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* (b=1, h=3, r=128:256, c=0:64) -> rows [1920..2047] *)
  slices_2d_window_strided [4%nat; 256%nat] 0%nat
    [(1%nat, 1%nat); (3%nat, 1%nat); (128%nat, 128%nat); (0%nat, 64%nat)]
    = (1920%nat, 0%nat, Some 128%nat, Some 64%nat) /\
  (* End-to-end eval_ref_write/read & eval_nki_ref_read isolation across heads & batches *)
  let st0 :=
    mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
      (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
      (fun _ => TileF32) (hbm_row_strides_of_decls [d4]) in
  let r_00 := mk_tile_ref (TbrHbm 0%nat "T4")
                [TisIndex (TixConst 0%Z); TisIndex (TixConst 0%Z);
                 TisRange (TixConst 0%Z) (TixConst 128%Z);
                 TisRange (TixConst 0%Z) (TixConst 64%Z)] in
  let r_01 := mk_tile_ref (TbrHbm 0%nat "T4")
                [TisIndex (TixConst 0%Z); TisIndex (TixConst 1%Z);
                 TisRange (TixConst 0%Z) (TixConst 128%Z);
                 TisRange (TixConst 0%Z) (TixConst 64%Z)] in
  let r_10 := mk_tile_ref (TbrHbm 0%nat "T4")
                [TisIndex (TixConst 1%Z); TisIndex (TixConst 0%Z);
                 TisRange (TixConst 0%Z) (TixConst 128%Z);
                 TisRange (TixConst 0%Z) (TixConst 64%Z)] in
  match eval_ref_write st0 r_00 (Some (128%nat, 64%nat)) (fun _ _ => 11%Z) with
  | Some st1 =>
      match eval_ref_write st1 r_01 (Some (128%nat, 64%nat)) (fun _ _ => 22%Z) with
      | Some st2 =>
          match eval_ref_write st2 r_10 (Some (128%nat, 64%nat)) (fun _ _ => 33%Z) with
          | Some st3 =>
              (tes_hbm st3 "T4" 0%nat 0%nat = 11%Z /\
               tes_hbm st3 "T4" 256%nat 0%nat = 22%Z /\
               tes_hbm st3 "T4" 1024%nat 0%nat = 33%Z /\
               match eval_ref_read st3 r_00,
                     eval_ref_read st3 r_01,
                     eval_nki_ref_read NmsHbm st3 (lower_ref_nki r_10) with
               | Some g00, Some g01, Some g10 =>
                   g00 0%nat 0%nat = 11%Z /\ g01 0%nat 0%nat = 22%Z /\ g10 0%nat 0%nat = 33%Z
               | _, _, _ => False
               end)
          | None => False
          end
      | None => False
      end
  | None => False
  end.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.

(** *** 10d. Fix 4: Honest BF16 Accumulator Drain Rounding vs FP32 Identity *)

Definition bf16_tag_hw_ops : tile_hw_ops := {|
  thw_eval_int := thw_eval_int witness_hw_ops;
  thw_eval_sci := thw_eval_sci witness_hw_ops;
  thw_eval_ratio := thw_eval_ratio witness_hw_ops;
  thw_bin_op := thw_bin_op witness_hw_ops;
  thw_uop := fun uop x =>
    match uop with
    | TileUnaryCast TileBF16 => Some (x + 1)%Z
    | _ => exact_int_uop uop x
    end;
  thw_lut_op := thw_lut_op witness_hw_ops;
  thw_act_op := thw_act_op witness_hw_ops;
  thw_red_step := thw_red_step witness_hw_ops;
  thw_matmul := thw_matmul witness_hw_ops;
  thw_transpose := thw_transpose witness_hw_ops;
  thw_bcast_row := thw_bcast_row witness_hw_ops;
  thw_causal_select := thw_causal_select witness_hw_ops;
  thw_affine_scan := thw_affine_scan witness_hw_ops
|}.

Theorem pr6_fix4_bf16_drain_rounding_regressions :
  let st0 :=
    psum_set
      (sbuf_alloc_state
         (sbuf_alloc_state
            (mk_tile_exec_state (fun _ => None) (fun _ => 0%Z)
               (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z) (fun _ _ _ => 0%Z)
               (fun _ => TileF32) (fun _ => []))
            "dst_bf" TileBF16 false)
         "dst_f32" TileF32 false)
      "acc" (fun _ _ => 100%Z) in
  let meta : nki_buf_meta_env := fun nm =>
    if String.eqb nm "acc" then Some (mk_nki_buf_meta 4%nat 4%nat TileF32)
    else if String.eqb nm "dst_bf" then Some (mk_nki_buf_meta 4%nat 4%nat TileBF16)
    else if String.eqb nm "dst_f32" then Some (mk_nki_buf_meta 4%nat 4%nat TileF32)
    else None in
  (* AtomicTileSemantics: BF16 drain invokes TileUnaryCast TileBF16 (100 -> 101); FP32 is identity (100) *)
  (exists st_bf st_f32 st_bf_sc,
     eval_tile_stmt bf16_tag_hw_ops st0
       (TsAccumDrain (tile_var_ref 0%nat "dst_bf") 0%Z "acc" 4%nat 4%nat None false) st_bf /\
     eval_tile_stmt bf16_tag_hw_ops st0
       (TsAccumDrain (tile_var_ref 1%nat "dst_f32") 0%Z "acc" 4%nat 4%nat None false) st_f32 /\
     eval_tile_stmt bf16_tag_hw_ops st0
       (TsAccumDrain (tile_var_ref 0%nat "dst_bf") 0%Z "acc" 4%nat 4%nat (Some (TscInt 2%Z)) false) st_bf_sc /\
     tes_sbuf st_bf "dst_bf" 0%nat 0%nat = 101%Z /\
     tes_sbuf st_f32 "dst_f32" 0%nat 0%nat = 100%Z /\
     tes_sbuf st_bf_sc "dst_bf" 0%nat 0%nat = 201%Z) /\
  (* AtomicBackendSemantics: NKI PSUM drain matches identically *)
  (exists st_bf st_f32 st_bf_sc,
     eval_nki_stmt meta bf16_tag_hw_ops st0
       (NsPsumDrain 0%Z (nki_var_ref "dst_bf") "acc" false) st_bf /\
     eval_nki_stmt meta bf16_tag_hw_ops st0
       (NsPsumDrain 0%Z (nki_var_ref "dst_f32") "acc" false) st_f32 /\
     eval_nki_stmt meta bf16_tag_hw_ops st0
       (NsPsumDrainScaled 0%Z (nki_var_ref "dst_bf") "acc" (NsvInt 2%Z)) st_bf_sc /\
     tes_sbuf st_bf "dst_bf" 0%nat 0%nat = 101%Z /\
     tes_sbuf st_f32 "dst_f32" 0%nat 0%nat = 100%Z /\
     tes_sbuf st_bf_sc "dst_bf" 0%nat 0%nat = 201%Z).
Proof.
  intros st0 meta. split.
  - eexists _, _, _. repeat split.
    + eapply EvalAccumDrainNoScale with (g_out := fun _ _ => 101%Z);
        [intros r c Hr Hc; reflexivity | reflexivity].
    + eapply EvalAccumDrainNoScale with (g_out := fun _ _ => 100%Z);
        [intros r c Hr Hc; reflexivity | reflexivity].
    + eapply EvalAccumDrainScaled with (s_val := 2%Z) (g_out := fun _ _ => 201%Z);
        [reflexivity | intros r c Hr Hc; reflexivity | reflexivity].
    + reflexivity.
    + reflexivity.
    + reflexivity.
  - eexists _, _, _. repeat split.
    + eapply EvalNkiPsumDrain with (g_out := fun _ _ => 101%Z);
        [reflexivity | reflexivity | intros r c Hr Hc; reflexivity | reflexivity].
    + eapply EvalNkiPsumDrain with (g_out := fun _ _ => 100%Z);
        [reflexivity | reflexivity | intros r c Hr Hc; reflexivity | reflexivity].
    + eapply EvalNkiPsumDrainScaled with (s_val := 2%Z) (g_out := fun _ _ => 201%Z);
        [reflexivity | reflexivity | reflexivity | intros r c Hr Hc; reflexivity | reflexivity].
    + reflexivity.
    + reflexivity.
    + reflexivity.
Qed.

(** *** 10e. Fix 5: Trainium SBUF Use-After-Free & Use-Before-Alloc Rejection *)

Definition tp_trn_uaf_read : tile_program :=
  mk_tile_program "trn_uaf_read" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") 128%nat 128%nat false;
      TsFreeTile 0%nat;
      (* Use-after-free: reading freed tile 0 in HBM store *)
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 0%nat "x_s") 128%nat 128%nat ].

Definition tp_trn_uaf_write : tile_program :=
  mk_tile_program "trn_uaf_write" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsFreeTile 0%nat;
      (* Use-after-free: writing freed tile 0 in HBM load *)
      TsHbmLoad (tile_var_ref 0%nat "x_s") (hbm_var_ref 0%nat "X") 128%nat 128%nat false ].

Definition tp_trn_uba : tile_program :=
  mk_tile_program "trn_uba" "nc_v2"
    [ hbm_decl_in 0%nat "X" 128%nat 128%nat TileF32;
      hbm_decl_out 1%nat "Y" 128%nat 128%nat TileF32 ]
    ["X"] ["Y"] [0%nat; 1%nat] [1%nat] [] 1%Z false
    [ (* Use-before-alloc: reading tile 0 before TsAllocTile 0 *)
      TsHbmStore (hbm_var_ref 1%nat "Y") (tile_var_ref 0%nat "x_s") 128%nat 128%nat;
      TsAllocTile 0%nat "x_s" 128%nat [128%nat] TileF32 false;
      TsFreeTile 0%nat ].

Theorem pr6_fix5_trn_sbuf_uaf_uba_regressions :
  let r0 := Build_trn_sbuf_rect 0%Z 128%Z 0%Z 512%Z in
  let r1 := Build_trn_sbuf_rect 0%Z 128%Z 512%Z 512%Z in
  (* Layer 1 allocator rejects use-after-free (read & write) and use-before-alloc *)
  allocate_trn_tile_program TrnNCv2 tp_trn_uaf_read = None /\
  allocate_trn_tile_program TrnNCv2 tp_trn_uaf_write = None /\
  allocate_trn_tile_program TrnNCv2 tp_trn_uba = None /\
  (* Layer 2 NKI printer rejects use-after-free *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_nki_kernel "nki_uaf" ["X"] ["Y"] false 1%Z
       [ NsHbmAlloc "Y" [NixConst 128%Z; NixConst 128%Z] NkiF32 false;
         NsSbufAlloc 0%nat "t0" r0 NkiF32 false;
         NsDmaLoad (nki_var_ref "t0") (nki_var_ref "X");
         NsSbufFree 0%nat;
         NsDmaStore (nki_var_ref "Y") (nki_var_ref "t0") ]) = None /\
  (* Layer 2 NKI printer rejects use-before-alloc *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_nki_kernel "nki_uba" ["X"] ["Y"] false 1%Z
       [ NsHbmAlloc "Y" [NixConst 128%Z; NixConst 128%Z] NkiF32 false;
         NsDmaLoad (nki_var_ref "t0") (nki_var_ref "X");
         NsSbufAlloc 0%nat "t0" r0 NkiF32 false;
         NsSbufFree 0%nat ]) = None /\
  (* Layer 2 NKI printer rejects stale variable name after slot-id reuse *)
  emit_verified_nki_kernel (trn1_default_target "dev")
    (mk_nki_kernel "nki_uaf_reused_bid" ["X"] ["Y"] false 1%Z
       [ NsHbmAlloc "Y" [NixConst 128%Z; NixConst 128%Z] NkiF32 false;
         NsSbufAlloc 0%nat "t0" r0 NkiF32 false;
         NsSbufFree 0%nat;
         NsSbufAlloc 0%nat "t1" r1 NkiF32 false;
         NsTensorScalar (nki_var_ref "t1") (nki_var_ref "t0") NkiAdd (NsvInt 1%Z) None false;
         NsSbufFree 0%nat ]) = None.
Proof.
  vm_compute. repeat split; reflexivity.
Qed.
