(** * Derived Theory for Hopper [wgmma] RS Register-A Layouts & FP16-Accumulator

    Zero-axiom proofs ([Closed under the global context]) over
    [Kcert.Spec.target.WgmmaRsAndFp16Acc]:
    - Legal [N] shape reflection ([wgmma_n_validb_spec]);
    - Full bijectivity & exact matrix coverage of [wgmma_rs_a16_lane] (64x16 = 1,024)
      and [wgmma_rs_a8_lane] (64x32 = 2,048) ([wgmma_rs_a16_lane_bijective],
      [wgmma_rs_a8_lane_bijective]);
    - Register packing/unpacking round-trip laws;
    - FlashAttention-3 zero-SMEM register handoff from D-accumulator to RS [wgmma]
      for FP16/BF16 (zero-shuffle exact identity) and FP8 (intra-quad register-only
      handoff) and RS-vs-SS operand equivalence ([wgmma_rs_matches_ss_operand]);
    - FP16-accumulator ([m64nNk16.f16.f16.f16]) K-tile chain budget composition
      ([h100_wgmma_fp16_acc_chain_error]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits FloatingNumericalBudget AccumulationBudget.
From Kcert.Spec.target Require Import MmaEnvelope WgmmaFp16Numerics WgmmaRsAndFp16Acc.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Legal [N] Shape Reflection *)

Theorem wgmma_n_validb_spec : forall N,
  wgmma_n_validb N = true <-> wgmma_n_valid N.
Proof.
  intro N. unfold wgmma_n_validb, wgmma_n_valid.
  rewrite !Bool.andb_true_iff, !Z.leb_le, Z.eqb_eq. lia.
Qed.

Lemma wgmma_n_valid_edges :
  wgmma_n_validb 8 = true /\ wgmma_n_validb 16 = true /\ wgmma_n_validb 256 = true /\
  wgmma_n_validb 0 = false /\ wgmma_n_validb 12 = false /\ wgmma_n_validb 264 = false.
Proof. repeat split; reflexivity. Qed.

(** ** 2. Bijectivity & Coverage of [wgmma_rs_a16_lane] (64x16 = 1,024) *)

Theorem wgmma_rs_a16_lane_bijective :
  (forall tid reg half,
     0 <= tid < 128 -> 0 <= reg < 4 -> 0 <= half < 2 ->
     let '(row, k) := wgmma_rs_a16_lane tid reg half in
     0 <= row < 64 /\ 0 <= k < 16 /\ wgmma_rs_a16_inv row k = (tid, reg, half)) /\
  (forall row k,
     0 <= row < 64 -> 0 <= k < 16 ->
     let '(tid, reg, half) := wgmma_rs_a16_inv row k in
     0 <= tid < 128 /\ 0 <= reg < 4 /\ 0 <= half < 2 /\
     wgmma_rs_a16_lane tid reg half = (row, k)).
Proof.
  split.
  - intros tid reg half Htid Hreg Hhalf.
    unfold wgmma_rs_a16_lane, wgmma_rs_a16_inv.
    pose proof (Z.div_mod tid 32 ltac:(lia)) as Htid32.
    pose proof (Z.mod_pos_bound tid 32 ltac:(lia)) as Htid32b.
    pose proof (Z.div_mod (tid mod 32) 4 ltac:(lia)) as Hl4.
    pose proof (Z.mod_pos_bound (tid mod 32) 4 ltac:(lia)) as Hl4b.
    pose proof (Z.div_mod reg 2 ltac:(lia)) as Hreg2.
    pose proof (Z.mod_pos_bound reg 2 ltac:(lia)) as Hreg2b.
    set (w := tid / 32) in *.
    set (l := tid mod 32) in *.
    set (g := l / 4) in *.
    set (q := l mod 4) in *.
    set (rh := reg / 2) in *.
    set (rl := reg mod 2) in *.
    assert (Hw : 0 <= w < 4) by (unfold w; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hg : 0 <= g < 8) by (unfold g; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrh : 0 <= rh < 2) by (unfold rh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    set (row := 16 * w + g + 8 * rl).
    set (col := 8 * rh + 2 * q + half).
    assert (Hrow_b : 0 <= row < 64) by lia.
    assert (Hcol_b : 0 <= col < 16) by lia.
    assert (Hrow_div16 : row / 16 = w).
    { unfold row. replace (16 * w + g + 8 * rl) with ((g + 8 * rl) + w * 16) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hrow_mod16 : row mod 16 = g + 8 * rl).
    { unfold row. replace (16 * w + g + 8 * rl) with ((g + 8 * rl) + w * 16) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hrow_mod8 : row mod 8 = g).
    { unfold row. replace (16 * w + g + 8 * rl) with (g + (2 * w + rl) * 8) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hrow16_div8 : (row mod 16) / 8 = rl).
    { rewrite Hrow_mod16. replace (g + 8 * rl) with (g + rl * 8) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_div8 : col / 8 = rh).
    { unfold col. replace (8 * rh + 2 * q + half) with ((2 * q + half) + rh * 8) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_mod8 : col mod 8 = 2 * q + half).
    { unfold col. replace (8 * rh + 2 * q + half) with ((2 * q + half) + rh * 8) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hcol8_div2 : (col mod 8) / 2 = q).
    { rewrite Hcol_mod8. replace (2 * q + half) with (half + q * 2) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_mod2 : col mod 2 = half).
    { unfold col. replace (8 * rh + 2 * q + half) with (half + (4 * rh + q) * 2) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Hrow_div16, Hrow_mod8, Hcol8_div2, Hrow16_div8, Hcol_div8, Hcol_mod2.
    repeat f_equal; lia.
  - intros row k Hrow Hk.
    unfold wgmma_rs_a16_inv, wgmma_rs_a16_lane.
    pose proof (Z.div_mod row 16 ltac:(lia)) as Hr16.
    pose proof (Z.mod_pos_bound row 16 ltac:(lia)) as Hr16b.
    pose proof (Z.div_mod (row mod 16) 8 ltac:(lia)) as Hr8.
    pose proof (Z.mod_pos_bound (row mod 16) 8 ltac:(lia)) as Hr8b.
    pose proof (Z.div_mod k 8 ltac:(lia)) as Hk8.
    pose proof (Z.mod_pos_bound k 8 ltac:(lia)) as Hk8b.
    pose proof (Z.div_mod (k mod 8) 2 ltac:(lia)) as Hk2.
    pose proof (Z.mod_pos_bound (k mod 8) 2 ltac:(lia)) as Hk2b.
    assert (Hrmod8 : row mod 8 = (row mod 16) mod 8).
    { replace row with (row mod 16 + (2 * (row / 16)) * 8) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    assert (Hkmod2 : k mod 2 = (k mod 8) mod 2).
    { replace k with (k mod 8 + (4 * (k / 8)) * 2) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    set (w := row / 16) in *.
    set (g := (row mod 16) mod 8) in *.
    set (rl := (row mod 16) / 8) in *.
    set (rh := k / 8) in *.
    set (q := (k mod 8) / 2) in *.
    set (half := (k mod 8) mod 2) in *.
    assert (Hw : 0 <= w < 4) by (unfold w; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrl : 0 <= rl < 2) by (unfold rl; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrh : 0 <= rh < 2) by (unfold rh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hq : 0 <= q < 4) by (unfold q; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    rewrite Hrmod8, Hkmod2. fold w g rl rh q half.
    set (tid := 32 * w + 4 * g + q).
    set (reg := rl + 2 * rh).
    assert (Htid_b : 0 <= tid < 128) by lia.
    assert (Hreg_b : 0 <= reg < 4) by lia.
    assert (Htid_div32 : tid / 32 = w).
    { unfold tid. replace (32 * w + 4 * g + q) with ((4 * g + q) + w * 32) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Htid_mod32 : tid mod 32 = 4 * g + q).
    { unfold tid. replace (32 * w + 4 * g + q) with ((4 * g + q) + w * 32) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hl_div4 : (tid mod 32) / 4 = g).
    { rewrite Htid_mod32. replace (4 * g + q) with (q + g * 4) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hl_mod4 : (tid mod 32) mod 4 = q).
    { rewrite Htid_mod32. replace (4 * g + q) with (q + g * 4) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hreg_div2 : reg / 2 = rh).
    { unfold reg. replace (rl + 2 * rh) with (rl + rh * 2) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hreg_mod2 : reg mod 2 = rl).
    { unfold reg. replace (rl + 2 * rh) with (rl + rh * 2) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Htid_div32, Hl_div4, Hl_mod4, Hreg_div2, Hreg_mod2.
    f_equal; lia.
Qed.

Theorem wgmma_rs_a16_lane_injective : forall t1 r1 h1 t2 r2 h2,
  0 <= t1 < 128 -> 0 <= r1 < 4 -> 0 <= h1 < 2 ->
  0 <= t2 < 128 -> 0 <= r2 < 4 -> 0 <= h2 < 2 ->
  wgmma_rs_a16_lane t1 r1 h1 = wgmma_rs_a16_lane t2 r2 h2 ->
  t1 = t2 /\ r1 = r2 /\ h1 = h2.
Proof.
  intros t1 r1 h1 t2 r2 h2 Ht1 Hr1 Hh1 Ht2 Hr2 Hh2 Heq.
  destruct wgmma_rs_a16_lane_bijective as [Hfwd _].
  pose proof (Hfwd t1 r1 h1 Ht1 Hr1 Hh1) as H1.
  pose proof (Hfwd t2 r2 h2 Ht2 Hr2 Hh2) as H2.
  destruct (wgmma_rs_a16_lane t1 r1 h1) as [row1 k1] eqn:E1.
  destruct (wgmma_rs_a16_lane t2 r2 h2) as [row2 k2] eqn:E2.
  inversion Heq; subst.
  destruct H1 as [_ [_ Hi1]]; destruct H2 as [_ [_ Hi2]].
  rewrite Hi1 in Hi2. inversion Hi2; auto.
Qed.

(** ** 3. Bijectivity & Coverage of [wgmma_rs_a8_lane] (64x32 = 2,048) *)

Theorem wgmma_rs_a8_lane_bijective :
  (forall tid reg byte,
     0 <= tid < 128 -> 0 <= reg < 4 -> 0 <= byte < 4 ->
     let '(row, k) := wgmma_rs_a8_lane tid reg byte in
     0 <= row < 64 /\ 0 <= k < 32 /\ wgmma_rs_a8_inv row k = (tid, reg, byte)) /\
  (forall row k,
     0 <= row < 64 -> 0 <= k < 32 ->
     let '(tid, reg, byte) := wgmma_rs_a8_inv row k in
     0 <= tid < 128 /\ 0 <= reg < 4 /\ 0 <= byte < 4 /\
     wgmma_rs_a8_lane tid reg byte = (row, k)).
Proof.
  split.
  - intros tid reg byte Htid Hreg Hbyte.
    unfold wgmma_rs_a8_lane, wgmma_rs_a8_inv.
    pose proof (Z.div_mod tid 32 ltac:(lia)) as Htid32.
    pose proof (Z.mod_pos_bound tid 32 ltac:(lia)) as Htid32b.
    pose proof (Z.div_mod (tid mod 32) 4 ltac:(lia)) as Hl4.
    pose proof (Z.mod_pos_bound (tid mod 32) 4 ltac:(lia)) as Hl4b.
    pose proof (Z.div_mod reg 2 ltac:(lia)) as Hreg2.
    pose proof (Z.mod_pos_bound reg 2 ltac:(lia)) as Hreg2b.
    set (w := tid / 32) in *.
    set (l := tid mod 32) in *.
    set (g := l / 4) in *.
    set (q := l mod 4) in *.
    set (rh := reg / 2) in *.
    set (rl := reg mod 2) in *.
    assert (Hw : 0 <= w < 4) by (unfold w; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hg : 0 <= g < 8) by (unfold g; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrh : 0 <= rh < 2) by (unfold rh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    set (row := 16 * w + g + 8 * rl).
    set (col := 16 * rh + 4 * q + byte).
    assert (Hrow_div16 : row / 16 = w).
    { unfold row. replace (16 * w + g + 8 * rl) with ((g + 8 * rl) + w * 16) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hrow_mod16 : row mod 16 = g + 8 * rl).
    { unfold row. replace (16 * w + g + 8 * rl) with ((g + 8 * rl) + w * 16) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hrow_mod8 : row mod 8 = g).
    { unfold row. replace (16 * w + g + 8 * rl) with (g + (2 * w + rl) * 8) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hrow16_div8 : (row mod 16) / 8 = rl).
    { rewrite Hrow_mod16. replace (g + 8 * rl) with (g + rl * 8) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_div16 : col / 16 = rh).
    { unfold col. replace (16 * rh + 4 * q + byte) with ((4 * q + byte) + rh * 16) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_mod16 : col mod 16 = 4 * q + byte).
    { unfold col. replace (16 * rh + 4 * q + byte) with ((4 * q + byte) + rh * 16) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hcol16_div4 : (col mod 16) / 4 = q).
    { rewrite Hcol_mod16. replace (4 * q + byte) with (byte + q * 4) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hcol_mod4 : col mod 4 = byte).
    { unfold col. replace (16 * rh + 4 * q + byte) with (byte + (4 * rh + q) * 4) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Hrow_div16, Hrow_mod8, Hcol16_div4, Hrow16_div8, Hcol_div16, Hcol_mod4.
    repeat f_equal; lia.
  - intros row k Hrow Hk.
    unfold wgmma_rs_a8_inv, wgmma_rs_a8_lane.
    pose proof (Z.div_mod row 16 ltac:(lia)) as Hr16.
    pose proof (Z.mod_pos_bound row 16 ltac:(lia)) as Hr16b.
    pose proof (Z.div_mod (row mod 16) 8 ltac:(lia)) as Hr8.
    pose proof (Z.mod_pos_bound (row mod 16) 8 ltac:(lia)) as Hr8b.
    pose proof (Z.div_mod k 16 ltac:(lia)) as Hk16.
    pose proof (Z.mod_pos_bound k 16 ltac:(lia)) as Hk16b.
    pose proof (Z.div_mod (k mod 16) 4 ltac:(lia)) as Hk4.
    pose proof (Z.mod_pos_bound (k mod 16) 4 ltac:(lia)) as Hk4b.
    assert (Hrmod8 : row mod 8 = (row mod 16) mod 8).
    { replace row with (row mod 16 + (2 * (row / 16)) * 8) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    assert (Hkmod4 : k mod 4 = (k mod 16) mod 4).
    { replace k with (k mod 16 + (4 * (k / 16)) * 4) at 1 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    set (w := row / 16) in *.
    set (g := (row mod 16) mod 8) in *.
    set (rl := (row mod 16) / 8) in *.
    set (rh := k / 16) in *.
    set (q := (k mod 16) / 4) in *.
    set (byte := (k mod 16) mod 4) in *.
    assert (Hw : 0 <= w < 4) by (unfold w; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrl : 0 <= rl < 2) by (unfold rl; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hrh : 0 <= rh < 2) by (unfold rh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    assert (Hq : 0 <= q < 4) by (unfold q; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
    rewrite Hrmod8, Hkmod4. fold w g rl rh q byte.
    set (tid := 32 * w + 4 * g + q).
    set (reg := rl + 2 * rh).
    assert (Htid_div32 : tid / 32 = w).
    { unfold tid. replace (32 * w + 4 * g + q) with ((4 * g + q) + w * 32) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Htid_mod32 : tid mod 32 = 4 * g + q).
    { unfold tid. replace (32 * w + 4 * g + q) with ((4 * g + q) + w * 32) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hl_div4 : (tid mod 32) / 4 = g).
    { rewrite Htid_mod32. replace (4 * g + q) with (q + g * 4) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hl_mod4 : (tid mod 32) mod 4 = q).
    { rewrite Htid_mod32. replace (4 * g + q) with (q + g * 4) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    assert (Hreg_div2 : reg / 2 = rh).
    { unfold reg. replace (rl + 2 * rh) with (rl + rh * 2) by ring.
      rewrite Z.div_add, Z.div_small by lia. lia. }
    assert (Hreg_mod2 : reg mod 2 = rl).
    { unfold reg. replace (rl + 2 * rh) with (rl + rh * 2) by ring.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Htid_div32, Hl_div4, Hl_mod4, Hreg_div2, Hreg_mod2.
    f_equal; lia.
Qed.

Theorem wgmma_rs_a8_lane_injective : forall t1 r1 b1 t2 r2 b2,
  0 <= t1 < 128 -> 0 <= r1 < 4 -> 0 <= b1 < 4 ->
  0 <= t2 < 128 -> 0 <= r2 < 4 -> 0 <= b2 < 4 ->
  wgmma_rs_a8_lane t1 r1 b1 = wgmma_rs_a8_lane t2 r2 b2 ->
  t1 = t2 /\ r1 = r2 /\ b1 = b2.
Proof.
  intros t1 r1 b1 t2 r2 b2 Ht1 Hr1 Hb1 Ht2 Hr2 Hb2 Heq.
  destruct wgmma_rs_a8_lane_bijective as [Hfwd _].
  pose proof (Hfwd t1 r1 b1 Ht1 Hr1 Hb1) as H1.
  pose proof (Hfwd t2 r2 b2 Ht2 Hr2 Hb2) as H2.
  destruct (wgmma_rs_a8_lane t1 r1 b1) as [row1 k1] eqn:E1.
  destruct (wgmma_rs_a8_lane t2 r2 b2) as [row2 k2] eqn:E2.
  inversion Heq; subst.
  destruct H1 as [_ [_ Hi1]]; destruct H2 as [_ [_ Hi2]].
  rewrite Hi1 in Hi2. inversion Hi2; auto.
Qed.

(** ** 4. Packing/Unpacking & Load/Extract Round-Trip Laws *)

Lemma wgmma_unpack_pack_b16x2 : forall lo hi half,
  0 <= lo < 65536 -> 0 <= hi < 65536 -> 0 <= half < 2 ->
  wgmma_unpack_b16 (wgmma_pack_b16x2 lo hi) half = if half =? 0 then lo else hi.
Proof.
  intros lo hi half Hlo Hhi Hh.
  unfold wgmma_unpack_b16, wgmma_pack_b16x2.
  rewrite (Z.mod_small lo 65536 Hlo), (Z.mod_small hi 65536 Hhi).
  assert (Hcases : half = 0 \/ half = 1) by lia.
  destruct Hcases as [-> | ->]; cbn [Z.eqb Z.pow Z.pow_pos Pos.iter];
    replace (lo + 65536 * hi) with (lo + hi * 65536) by ring.
  - rewrite Z.div_1_r, Z.mod_add, Z.mod_small by lia. reflexivity.
  - rewrite Z.div_add, Z.div_small, Z.add_0_l, Z.mod_small by lia. reflexivity.
Qed.

Lemma wgmma_unpack_pack_b8x4 : forall b0 b1 b2 b3 idx,
  0 <= b0 < 256 -> 0 <= b1 < 256 -> 0 <= b2 < 256 -> 0 <= b3 < 256 ->
  0 <= idx < 4 ->
  wgmma_unpack_b8 (wgmma_pack_b8x4 b0 b1 b2 b3) idx =
  if idx =? 0 then b0 else if idx =? 1 then b1 else if idx =? 2 then b2 else b3.
Proof.
  intros b0 b1 b2 b3 idx H0 H1 H2 H3 Hi.
  unfold wgmma_unpack_b8, wgmma_pack_b8x4.
  rewrite (Z.mod_small b0 256 H0), (Z.mod_small b1 256 H1),
          (Z.mod_small b2 256 H2), (Z.mod_small b3 256 H3).
  assert (Hcases : idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3) by lia.
  destruct Hcases as [-> | [-> | [-> | ->]]]; cbn [Z.eqb].
  - change (2 ^ (8 * 0)) with 1. rewrite Z.div_1_r.
    replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
      with (b0 + (b1 + 256 * b2 + 65536 * b3) * 256) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
  - change (2 ^ (8 * 1)) with 256.
    replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
      with (b0 + (b1 + 256 * b2 + 65536 * b3) * 256) by ring.
    rewrite Z.div_add, Z.div_small, Z.add_0_l by lia.
    replace (b1 + 256 * b2 + 65536 * b3) with (b1 + (b2 + 256 * b3) * 256) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
  - change (2 ^ (8 * 2)) with 65536.
    replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
      with ((b0 + 256 * b1) + (b2 + 256 * b3) * 65536) by ring.
    rewrite Z.div_add, Z.div_small, Z.add_0_l by lia.
    replace (b2 + 256 * b3) with (b2 + b3 * 256) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity.
  - change (2 ^ (8 * 3)) with 16777216.
    replace (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)
      with ((b0 + 256 * b1 + 65536 * b2) + b3 * 16777216) by ring.
    rewrite Z.div_add, Z.div_small, Z.add_0_l, Z.mod_small by lia. reflexivity.
Qed.

Theorem wgmma_rs_extract_load_a16 : forall A row k,
  (forall r c, 0 <= r < 64 -> 0 <= c < 16 -> 0 <= A r c < 65536) ->
  0 <= row < 64 -> 0 <= k < 16 ->
  wgmma_rs_extract_a16 (wgmma_rs_load_a16 A) row k = A row k.
Proof.
  intros A row k HA Hrow Hk.
  destruct wgmma_rs_a16_lane_bijective as [Hfwd Hbwd].
  pose proof (Hbwd row k Hrow Hk) as Hinv.
  unfold wgmma_rs_extract_a16, wgmma_rs_load_a16.
  destruct (wgmma_rs_a16_inv row k) as [[tid reg] half].
  destruct Hinv as [Htid [Hreg [Hhalf Hlane]]].
  pose proof (Hfwd tid reg 0 Htid Hreg ltac:(lia)) as Hb0.
  pose proof (Hfwd tid reg 1 Htid Hreg ltac:(lia)) as Hb1.
  destruct (wgmma_rs_a16_lane tid reg 0) as [r0 k0] eqn:E0.
  destruct (wgmma_rs_a16_lane tid reg 1) as [r1 k1] eqn:E1.
  destruct Hb0 as [Hr0 [Hk0 _]]; destruct Hb1 as [Hr1 [Hk1 _]].
  rewrite wgmma_unpack_pack_b16x2 by auto.
  assert (Hcases : half = 0 \/ half = 1) by lia.
  destruct Hcases as [-> | ->]; cbn.
  - rewrite E0 in Hlane. inversion Hlane; reflexivity.
  - rewrite E1 in Hlane. inversion Hlane; reflexivity.
Qed.

Theorem wgmma_rs_extract_load_a8 : forall A row k,
  (forall r c, 0 <= r < 64 -> 0 <= c < 32 -> 0 <= A r c < 256) ->
  0 <= row < 64 -> 0 <= k < 32 ->
  wgmma_rs_extract_a8 (wgmma_rs_load_a8 A) row k = A row k.
Proof.
  intros A row k HA Hrow Hk.
  destruct wgmma_rs_a8_lane_bijective as [Hfwd Hbwd].
  pose proof (Hbwd row k Hrow Hk) as Hinv.
  unfold wgmma_rs_extract_a8, wgmma_rs_load_a8.
  destruct (wgmma_rs_a8_inv row k) as [[tid reg] byte].
  destruct Hinv as [Htid [Hreg [Hbyte Hlane]]].
  pose proof (Hfwd tid reg 0 Htid Hreg ltac:(lia)) as Hb0.
  pose proof (Hfwd tid reg 1 Htid Hreg ltac:(lia)) as Hb1.
  pose proof (Hfwd tid reg 2 Htid Hreg ltac:(lia)) as Hb2.
  pose proof (Hfwd tid reg 3 Htid Hreg ltac:(lia)) as Hb3.
  destruct (wgmma_rs_a8_lane tid reg 0) as [r0 k0] eqn:E0.
  destruct (wgmma_rs_a8_lane tid reg 1) as [r1 k1] eqn:E1.
  destruct (wgmma_rs_a8_lane tid reg 2) as [r2 k2] eqn:E2.
  destruct (wgmma_rs_a8_lane tid reg 3) as [r3 k3] eqn:E3.
  destruct Hb0 as [Hr0 [Hk0 _]]; destruct Hb1 as [Hr1 [Hk1 _]].
  destruct Hb2 as [Hr2 [Hk2 _]]; destruct Hb3 as [Hr3 [Hk3 _]].
  rewrite wgmma_unpack_pack_b8x4 by auto.
  assert (Hcases : byte = 0 \/ byte = 1 \/ byte = 2 \/ byte = 3) by lia.
  destruct Hcases as [-> | [-> | [-> | ->]]]; cbn.
  - rewrite E0 in Hlane. inversion Hlane; reflexivity.
  - rewrite E1 in Hlane. inversion Hlane; reflexivity.
  - rewrite E2 in Hlane. inversion Hlane; reflexivity.
  - rewrite E3 in Hlane. inversion Hlane; reflexivity.
Qed.

(** ** 5. FlashAttention-3 Zero-SMEM Register Handoff (D-Accumulator -> RS [wgmma]) *)

(** Exact zero-shuffle identity for FP16-accumulator D -> RS FP16/BF16 A. *)
Theorem fa3_d_f16_matches_rs_a16 : forall tid reg half,
  wgmma_d_f16_lane tid reg half = wgmma_rs_a16_lane tid reg half.
Proof. intros tid reg half. reflexivity. Qed.

(** Exact zero-shuffle identity for FP32-accumulator D -> RS FP16/BF16 A:
    each thread packs its own [d[2*reg]] and [d[2*reg+1]] into [a[reg]] with
    zero cross-lane shuffles and zero shared memory. *)
Theorem fa3_d_f32_matches_rs_a16 : forall tid reg half,
  0 <= reg < 4 -> 0 <= half < 2 ->
  wgmma_d_f32_lane tid (2 * reg + half) = wgmma_rs_a16_lane tid reg half.
Proof.
  intros tid reg half Hreg Hhalf.
  unfold wgmma_d_f32_lane, wgmma_rs_a16_lane.
  assert (Hdiv2 : (2 * reg + half) / 2 = reg).
  { replace (2 * reg + half) with (half + reg * 2) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hmod2 : (2 * reg + half) mod 2 = half).
  { replace (2 * reg + half) with (half + reg * 2) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
  assert (Hdiv4 : (2 * reg + half) / 4 = reg / 2).
  { pose proof (Z.div_mod reg 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound reg 2 ltac:(lia)).
    replace (2 * reg + half) with ((2 * (reg mod 2) + half) + (reg / 2) * 4) by lia.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  rewrite Hdiv2, Hmod2, Hdiv4. reflexivity.
Qed.

(** Zero-SMEM FP16/BF16 FlashAttention-3 register handoff: each thread narrows
    its own D-accumulator registers directly into RS [fragA]. *)
Definition fa3_handoff_f32_to_a16 (narrow : Z -> Z) (d_regs : Z -> Z -> Z) (tid reg : Z) : Z :=
  wgmma_pack_b16x2 (narrow (d_regs tid (2 * reg))) (narrow (d_regs tid (2 * reg + 1))).

Theorem fa3_handoff_f32_to_a16_exact : forall P narrow d_regs,
  (forall tid dreg, 0 <= tid < 128 -> 0 <= dreg < 8 ->
     let '(r, c) := wgmma_d_f32_lane tid dreg in d_regs tid dreg = P r c) ->
  (forall x, 0 <= narrow x < 65536) ->
  forall row k, 0 <= row < 64 -> 0 <= k < 16 ->
    wgmma_rs_extract_a16 (fa3_handoff_f32_to_a16 narrow d_regs) row k = narrow (P row k).
Proof.
  intros P narrow d_regs HD Hnar row k Hrow Hk.
  assert (Hload : forall tid reg, 0 <= tid < 128 -> 0 <= reg < 4 ->
    fa3_handoff_f32_to_a16 narrow d_regs tid reg =
    wgmma_rs_load_a16 (fun r c => narrow (P r c)) tid reg).
  { intros tid reg Htid Hreg.
    unfold fa3_handoff_f32_to_a16, wgmma_rs_load_a16.
    pose proof (HD tid (2 * reg + 0) Htid ltac:(lia)) as H0.
    pose proof (HD tid (2 * reg + 1) Htid ltac:(lia)) as H1.
    rewrite (fa3_d_f32_matches_rs_a16 tid reg 0 Hreg ltac:(lia)) in H0.
    rewrite (fa3_d_f32_matches_rs_a16 tid reg 1 Hreg ltac:(lia)) in H1.
    replace (2 * reg + 0) with (2 * reg) in H0 by lia.
    destruct (wgmma_rs_a16_lane tid reg 0) as [r0 k0].
    destruct (wgmma_rs_a16_lane tid reg 1) as [r1 k1].
    rewrite H0, H1. reflexivity. }
  unfold wgmma_rs_extract_a16.
  destruct wgmma_rs_a16_lane_bijective as [_ Hbwd].
  pose proof (Hbwd row k Hrow Hk) as Hinv.
  destruct (wgmma_rs_a16_inv row k) as [[tid reg] half] eqn:Einv.
  destruct Hinv as [Htid [Hreg [Hhalf _]]].
  rewrite Hload by assumption.
  pose proof (wgmma_rs_extract_load_a16 (fun r c => narrow (P r c)) row k
    (fun r c _ _ => Hnar (P r c)) Hrow Hk) as Hex.
  unfold wgmma_rs_extract_a16 in Hex. rewrite Einv in Hex. exact Hex.
Qed.

(** Zero-SMEM FP8 FlashAttention-3 intra-quad register-only handoff:
    every thread [tid] pulls its 4 packed FP8 bytes from threads in the SAME
    4-thread quad ([tid' / 4 = tid / 4], warp [shfl.sync] + [prmt], zero SMEM). *)
Definition fa3_fp8_d_src (tid reg byte : Z) : Z * Z :=
  let quad_base := 4 * (tid / 4) in
  let q := tid mod 4 in
  let src_tid := quad_base + 2 * (q mod 2) + byte / 2 in
  let src_dreg := 4 * (2 * (reg / 2) + q / 2) + 2 * (reg mod 2) + byte mod 2 in
  (src_tid, src_dreg).

Theorem fa3_fp8_d_src_same_quad_and_exact : forall tid reg byte,
  0 <= tid < 128 -> 0 <= reg < 4 -> 0 <= byte < 4 ->
  let '(src_tid, src_dreg) := fa3_fp8_d_src tid reg byte in
  0 <= src_tid < 128 /\ src_tid / 4 = tid / 4 /\ 0 <= src_dreg < 16 /\
  wgmma_d_f32_lane src_tid src_dreg = wgmma_rs_a8_lane tid reg byte.
Proof.
  intros tid reg byte Htid Hreg Hbyte.
  unfold fa3_fp8_d_src, wgmma_d_f32_lane, wgmma_rs_a8_lane.
  pose proof (Z.div_mod tid 32 ltac:(lia)) as Htid32.
  pose proof (Z.mod_pos_bound tid 32 ltac:(lia)) as Htid32b.
  pose proof (Z.div_mod (tid mod 32) 4 ltac:(lia)) as Hl4.
  pose proof (Z.mod_pos_bound (tid mod 32) 4 ltac:(lia)) as Hl4b.
  pose proof (Z.div_mod tid 4 ltac:(lia)) as Ht4.
  pose proof (Z.mod_pos_bound tid 4 ltac:(lia)) as Ht4b.
  assert (Hqt : tid mod 4 = (tid mod 32) mod 4).
  { replace tid with (tid mod 32 + (8 * (tid / 32)) * 4) at 1 by lia.
    rewrite Z.mod_add by lia. reflexivity. }
  assert (Ht4_eq : tid / 4 = 8 * (tid / 32) + (tid mod 32) / 4).
  { replace tid with ((tid mod 32) mod 4 + (8 * (tid / 32) + (tid mod 32) / 4) * 4) at 1 by lia.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  pose proof (Z.div_mod (tid mod 4) 2 ltac:(lia)) as Hq2.
  pose proof (Z.mod_pos_bound (tid mod 4) 2 ltac:(lia)) as Hq2b.
  pose proof (Z.div_mod reg 2 ltac:(lia)) as Hr2.
  pose proof (Z.mod_pos_bound reg 2 ltac:(lia)) as Hr2b.
  pose proof (Z.div_mod byte 2 ltac:(lia)) as Hb2.
  pose proof (Z.mod_pos_bound byte 2 ltac:(lia)) as Hb2b.
  set (w := tid / 32) in *.
  set (g := (tid mod 32) / 4) in *.
  set (q := tid mod 4) in *.
  set (qh := q / 2) in *.
  set (ql := q mod 2) in *.
  set (rh := reg / 2) in *.
  set (rl := reg mod 2) in *.
  set (bh := byte / 2) in *.
  set (bl := byte mod 2) in *.
  assert (Hw : 0 <= w < 4) by (unfold w; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hg : 0 <= g < 8) by (unfold g; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hqh : 0 <= qh < 2) by (unfold qh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hrh : 0 <= rh < 2) by (unfold rh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  assert (Hbh : 0 <= bh < 2) by (unfold bh; split; [apply Z.div_pos | apply Z.div_lt_upper_bound]; lia).
  set (q' := 2 * ql + bh).
  set (st := 4 * (tid / 4) + q').
  set (sd := 4 * (2 * rh + qh) + 2 * rl + bl).
  assert (Hst_eq : st = 32 * w + 4 * g + q') by (unfold st; rewrite Ht4_eq; lia).
  assert (Hst_div4 : st / 4 = tid / 4).
  { unfold st. replace (4 * (tid / 4) + q') with (q' + (tid / 4) * 4) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hst_div32 : st / 32 = w).
  { rewrite Hst_eq. replace (32 * w + 4 * g + q') with ((4 * g + q') + w * 32) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hst_mod32 : st mod 32 = 4 * g + q').
  { rewrite Hst_eq. replace (32 * w + 4 * g + q') with ((4 * g + q') + w * 32) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
  assert (Hst_l_div4 : (st mod 32) / 4 = g).
  { rewrite Hst_mod32. replace (4 * g + q') with (q' + g * 4) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hst_l_mod4 : (st mod 32) mod 4 = q').
  { rewrite Hst_mod32. replace (4 * g + q') with (q' + g * 4) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
  assert (Hsd_div4 : sd / 4 = 2 * rh + qh).
  { unfold sd. replace (4 * (2 * rh + qh) + 2 * rl + bl) with ((2 * rl + bl) + (2 * rh + qh) * 4) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hsd_div2 : sd / 2 = 2 * (2 * rh + qh) + rl).
  { unfold sd. replace (4 * (2 * rh + qh) + 2 * rl + bl) with (bl + (2 * (2 * rh + qh) + rl) * 2) by ring.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  assert (Hsd_div2_mod2 : (sd / 2) mod 2 = rl).
  { rewrite Hsd_div2. replace (2 * (2 * rh + qh) + rl) with (rl + (2 * rh + qh) * 2) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
  assert (Hsd_mod2 : sd mod 2 = bl).
  { unfold sd. replace (4 * (2 * rh + qh) + 2 * rl + bl) with (bl + (2 * (2 * rh + qh) + rl) * 2) by ring.
    rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
  assert (Hst_b : 0 <= st < 128) by lia.
  assert (Hsd_b : 0 <= sd < 16) by lia.
  cbv zeta.
  fold w g q qh ql rh rl bh bl.
  replace (4 * (tid / 4) + 2 * ql + bh) with st by (unfold st, q'; ring).
  fold sd.
  repeat split; try lia.
  rewrite Hst_div32, Hst_l_div4, Hst_l_mod4, Hsd_div4, Hsd_div2_mod2, Hsd_mod2.
  rewrite <- Hqt. f_equal; unfold q'; lia.
Qed.

Definition fa3_handoff_f32_to_a8 (quant : Z -> Z) (d_regs : Z -> Z -> Z) (tid reg : Z) : Z :=
  let '(t0, r0) := fa3_fp8_d_src tid reg 0 in
  let '(t1, r1) := fa3_fp8_d_src tid reg 1 in
  let '(t2, r2) := fa3_fp8_d_src tid reg 2 in
  let '(t3, r3) := fa3_fp8_d_src tid reg 3 in
  wgmma_pack_b8x4 (quant (d_regs t0 r0)) (quant (d_regs t1 r1))
                  (quant (d_regs t2 r2)) (quant (d_regs t3 r3)).

Theorem fa3_handoff_f32_to_a8_exact : forall P quant d_regs,
  (forall tid dreg, 0 <= tid < 128 -> 0 <= dreg < 16 ->
     let '(r, c) := wgmma_d_f32_lane tid dreg in d_regs tid dreg = P r c) ->
  (forall x, 0 <= quant x < 256) ->
  forall row k, 0 <= row < 64 -> 0 <= k < 32 ->
    wgmma_rs_extract_a8 (fa3_handoff_f32_to_a8 quant d_regs) row k = quant (P row k).
Proof.
  intros P quant d_regs HD Hq row k Hrow Hk.
  assert (Hload : forall tid reg, 0 <= tid < 128 -> 0 <= reg < 4 ->
    fa3_handoff_f32_to_a8 quant d_regs tid reg =
    wgmma_rs_load_a8 (fun r c => quant (P r c)) tid reg).
  { intros tid reg Htid Hreg.
    unfold fa3_handoff_f32_to_a8, wgmma_rs_load_a8.
    pose proof (fa3_fp8_d_src_same_quad_and_exact tid reg 0 Htid Hreg ltac:(lia)) as S0.
    pose proof (fa3_fp8_d_src_same_quad_and_exact tid reg 1 Htid Hreg ltac:(lia)) as S1.
    pose proof (fa3_fp8_d_src_same_quad_and_exact tid reg 2 Htid Hreg ltac:(lia)) as S2.
    pose proof (fa3_fp8_d_src_same_quad_and_exact tid reg 3 Htid Hreg ltac:(lia)) as S3.
    destruct (fa3_fp8_d_src tid reg 0) as [t0 r0]; destruct S0 as [Ht0 [_ [Hr0 E0]]].
    destruct (fa3_fp8_d_src tid reg 1) as [t1 r1]; destruct S1 as [Ht1 [_ [Hr1 E1]]].
    destruct (fa3_fp8_d_src tid reg 2) as [t2 r2]; destruct S2 as [Ht2 [_ [Hr2 E2]]].
    destruct (fa3_fp8_d_src tid reg 3) as [t3 r3]; destruct S3 as [Ht3 [_ [Hr3 E3]]].
    pose proof (HD t0 r0 Ht0 Hr0) as D0; rewrite E0 in D0.
    pose proof (HD t1 r1 Ht1 Hr1) as D1; rewrite E1 in D1.
    pose proof (HD t2 r2 Ht2 Hr2) as D2; rewrite E2 in D2.
    pose proof (HD t3 r3 Ht3 Hr3) as D3; rewrite E3 in D3.
    destruct (wgmma_rs_a8_lane tid reg 0) as [a0 b0].
    destruct (wgmma_rs_a8_lane tid reg 1) as [a1 b1].
    destruct (wgmma_rs_a8_lane tid reg 2) as [a2 b2].
    destruct (wgmma_rs_a8_lane tid reg 3) as [a3 b3].
    rewrite D0, D1, D2, D3. reflexivity. }
  unfold wgmma_rs_extract_a8.
  destruct wgmma_rs_a8_lane_bijective as [_ Hbwd].
  pose proof (Hbwd row k Hrow Hk) as Hinv.
  destruct (wgmma_rs_a8_inv row k) as [[tid reg] byte] eqn:Einv.
  destruct Hinv as [Htid [Hreg [Hbyte _]]].
  rewrite Hload by assumption.
  pose proof (wgmma_rs_extract_load_a8 (fun r c => quant (P r c)) row k
    (fun r c _ _ => Hq (P r c)) Hrow Hk) as Hex.
  unfold wgmma_rs_extract_a8 in Hex. rewrite Einv in Hex. exact Hex.
Qed.

(** Unified FlashAttention-3 register handoff theorem: a warpgroup holding [P]
    in its D-accumulator layout feeds directly into RS [wgmma] with zero SMEM
    store/load, and under [h100_wgmma_rs_conformance] the decoded RS operand
    equals the converted [P] matrix element-for-element on every [(row, k)]. *)
Definition fa3_handoff_frag (dt : wgmma_rs_dtype) (conv : Z -> Z)
    (d_regs : Z -> Z -> Z) (tid reg : Z) : Z :=
  match dt with
  | WgmmaRsF16 | WgmmaRsBf16 => fa3_handoff_f32_to_a16 conv d_regs tid reg
  | WgmmaRsE4m3 | WgmmaRsE5m2 => fa3_handoff_f32_to_a8 conv d_regs tid reg
  end.

Theorem wgmma_rs_matches_ss_operand :
  forall rs_dev ss_dev dt N P conv d_regs B C D_out,
    h100_wgmma_rs_conformance rs_dev ss_dev ->
    wgmma_n_valid N ->
    (forall tid dreg, 0 <= tid < 128 -> 0 <= dreg < wgmma_rs_kdim dt / 2 ->
       let '(r, c) := wgmma_d_f32_lane tid dreg in d_regs tid dreg = P r c) ->
    (forall x,
       match dt with
       | WgmmaRsF16 | WgmmaRsBf16 => 0 <= conv x < 65536
       | WgmmaRsE4m3 | WgmmaRsE5m2 => 0 <= conv x < 256
       end) ->
    rs_dev dt N (fa3_handoff_frag dt conv d_regs) B C D_out ->
    ss_dev dt N (wgmma_rs_decoded_a dt (fa3_handoff_frag dt conv d_regs)) B C D_out /\
    (forall row k, 0 <= row < 64 -> 0 <= k < wgmma_rs_kdim dt ->
       wgmma_rs_decoded_a dt (fa3_handoff_frag dt conv d_regs) row k = conv (P row k)).
Proof.
  intros rs_dev ss_dev dt N P conv d_regs B C D_out Hconf HN HD Hconv Hrs.
  split.
  - exact (Hconf dt N (fa3_handoff_frag dt conv d_regs) B C D_out HN Hrs).
  - intros row k Hrow Hk.
    destruct dt; cbn in *.
    + exact (fa3_handoff_f32_to_a16_exact P conv d_regs HD Hconv row k Hrow Hk).
    + exact (fa3_handoff_f32_to_a16_exact P conv d_regs HD Hconv row k Hrow Hk).
    + exact (fa3_handoff_f32_to_a8_exact P conv d_regs HD Hconv row k Hrow Hk).
    + exact (fa3_handoff_f32_to_a8_exact P conv d_regs HD Hconv row k Hrow Hk).
Qed.

(** ** 6. FP16-Accumulator ([m64nNk16.f16.f16.f16]) Envelope & K-Tile Chain Budget *)

Theorem wgmma_fp16_acc_zero_operand : wgmma_fp16_operandb 0 = true.
Proof. reflexivity. Qed.

Theorem wgmma_fp16_acc_guard_nonvacuous :
  mma_guardb wgmma_fp16_acc_spec h100_wgmma_fp16_acc_parameters
    {| mma_left := repeat 15360 16;
       mma_right := repeat 15360 16;
       mma_accumulator := 15360 |} = true.
Proof. vm_compute. reflexivity. Qed.

Lemma wgmma_fp16_acc_scale_exact :
  wgmma_fp16_acc_seed_scale = 2 ^ (48 - 24) /\
  wgmma_fp16_acc_maximum = 65504 * 2 ^ 48.
Proof. split; reflexivity. Qed.

Theorem h100_wgmma_fp16_acc_native_checked : forall native input actual,
  h100_wgmma_fp16_acc_conformance native ->
  mma_guardb wgmma_fp16_acc_spec h100_wgmma_fp16_acc_parameters input = true ->
  native input actual ->
  mma_output_check wgmma_fp16_acc_spec h100_wgmma_fp16_acc_parameters input actual = true.
Proof.
  intros native input actual Hc Hg Hn.
  exact (conforming_mma_result_checked wgmma_fp16_acc_spec h100_wgmma_fp16_acc_parameters
    native input actual Hc Hg Hn).
Qed.

Theorem wgmma_fp16_acc_tile_budget_zero : forall parameters norm,
  wgmma_fp16_acc_tile_budget 0%nat parameters norm = 0.
Proof. intros parameters norm. reflexivity. Qed.

Theorem wgmma_fp16_acc_tile_budget_nonnegative : forall steps parameters norm,
  0 <= norm -> 0 <= wgmma_fp16_acc_tile_budget steps parameters norm.
Proof.
  intros steps parameters norm Hnorm.
  unfold wgmma_fp16_acc_tile_budget.
  apply accumulation_error_nonnegative;
    [apply mma_denominator_positive | apply mma_flush_noise_nonnegative | exact Hnorm].
Qed.

Theorem wgmma_fp16_acc_tile_budget_monotone : forall steps parameters first second,
  first <= second ->
  wgmma_fp16_acc_tile_budget steps parameters first <=
  wgmma_fp16_acc_tile_budget steps parameters second.
Proof.
  intros steps parameters first second Hle.
  unfold wgmma_fp16_acc_tile_budget.
  apply accumulation_error_budget_monotone;
    [apply mma_denominator_positive | exact Hle].
Qed.

Theorem wgmma_fp16_acc_tile_budget_chunks : forall first second parameters norm,
  wgmma_fp16_acc_tile_budget (first + second)%nat parameters norm =
  wgmma_fp16_acc_tile_budget first parameters norm +
  wgmma_fp16_acc_tile_budget second parameters
    (norm + wgmma_fp16_acc_tile_budget first parameters norm).
Proof.
  intros first second parameters norm.
  unfold wgmma_fp16_acc_tile_budget.
  rewrite Nat.mul_add_distr_r.
  apply accumulation_error_budget_chunks.
Qed.

Inductive wgmma_fp16_acc_native_chain (parameters : mma_envelope_parameters)
    (native : mma_dot -> Z -> Prop) : Z -> list (list Z * list Z) -> Z -> Prop :=
| WgmmaFp16AccChainDone : forall seed,
    wgmma_fp16_acc_native_chain parameters native seed [] seed
| WgmmaFp16AccChainStep : forall seed lhs rhs middle rest final,
    mma_guardb wgmma_fp16_acc_spec parameters
      {| mma_left := lhs; mma_right := rhs; mma_accumulator := seed |} = true ->
    native {| mma_left := lhs; mma_right := rhs; mma_accumulator := seed |} middle ->
    wgmma_fp16_acc_native_chain parameters native middle rest final ->
    wgmma_fp16_acc_native_chain parameters native seed ((lhs, rhs) :: rest) final.

Lemma wgmma_fp16_acc_native_chain_envelopes : forall parameters native seed steps final,
  wgmma_fp16_acc_numerical_conformance parameters native ->
  wgmma_fp16_acc_native_chain parameters native seed steps final ->
  mma_chain wgmma_fp16_acc_spec parameters seed steps final.
Proof.
  intros parameters native seed steps final Conforming Chain.
  induction Chain; [constructor | econstructor; [eapply Conforming; eassumption | exact IHChain]].
Qed.

Theorem wgmma_fp16_acc_chain_error : forall parameters native seed steps final products seed_units,
  wgmma_fp16_acc_numerical_conformance parameters native ->
  wgmma_fp16_acc_native_chain parameters native seed steps final ->
  mma_chain_products wgmma_fp16_acc_spec steps = Some products ->
  floating_finite_units Binary16 seed = Some seed_units ->
  exists final_units,
    floating_finite_units Binary16 final = Some final_units /\
    Z.abs (wgmma_fp16_acc_seed_scale * final_units -
           (wgmma_fp16_acc_seed_scale * seed_units + mma_sum products)) <=
      wgmma_fp16_acc_tile_budget (length steps) parameters
        (Z.abs (wgmma_fp16_acc_seed_scale * seed_units) + mma_abs_sum products).
Proof.
  intros parameters native seed steps final products seed_units Conforming Chain Products Seed.
  pose proof (mma_chain_error wgmma_fp16_acc_spec parameters seed steps final products seed_units
    (wgmma_fp16_acc_native_chain_envelopes parameters native seed steps final Conforming Chain)
    Products Seed) as [final_units [Final Bound]].
  rewrite !mma_scale_mul in Bound.
  exists final_units. split; [exact Final | exact Bound].
Qed.

Theorem h100_wgmma_fp16_acc_chain_error : forall native seed steps final products seed_units,
  h100_wgmma_fp16_acc_conformance native ->
  wgmma_fp16_acc_native_chain h100_wgmma_fp16_acc_parameters native seed steps final ->
  mma_chain_products wgmma_fp16_acc_spec steps = Some products ->
  floating_finite_units Binary16 seed = Some seed_units ->
  exists final_units,
    floating_finite_units Binary16 final = Some final_units /\
    Z.abs (wgmma_fp16_acc_seed_scale * final_units -
           (wgmma_fp16_acc_seed_scale * seed_units + mma_sum products)) <=
      wgmma_fp16_acc_tile_budget (length steps) h100_wgmma_fp16_acc_parameters
        (Z.abs (wgmma_fp16_acc_seed_scale * seed_units) + mma_abs_sum products).
Proof.
  intros native. exact (wgmma_fp16_acc_chain_error h100_wgmma_fp16_acc_parameters native).
Qed.
