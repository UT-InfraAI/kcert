(** * PTX [stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16] specification (PTX ISA 8.3+, sm_90a)

    Models Hopper's warp-cooperative shared-memory matrix store instruction
    [stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16] and its exact inverse
    correspondence with [ldmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16]:

    - Lane-to-[(matrix, row, col)] mapping for [m8n8.x1], [m8n8.x2], and [m8n8.x4],
      in both normal and [.trans] layouts, with exact inverse [(matrix, row, col) -> (lane, reg, half)];
    - 128-byte swizzle shared-memory byte offset ([stmatrix_smem_addr], matching
      [WgmmaTf32Contraction.wg_xor_swizzle 3]) and the 16-byte row-pointer alignment
      requirement ([stmatrix_row_aligned], [stmatrix_row_ptrs_valid]);
    - Exact injectivity ([stmatrix_write_addr_injective], [stmatrix_no_write_race],
      [stmatrix_sw128_no_write_race]): no two [(lane, reg, half)] tuples in a warp
      write overlapping 2-byte halfword slots, guaranteeing zero intra-warp SMEM
      write-write races;
    - Exact round-trip equivalence with [ldmatrix] ([stmatrix_ldmatrix_spec_roundtrip],
      [stmatrix_ldmatrix_roundtrip]) and cross-transpose correspondence;
    - Conditional device premise [h100_stmatrix_conformance] (zero axioms). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import WgmmaTf32Contraction.
Import ListNotations.

(** ** Instruction shape variants *)

Inductive stmatrix_num : Type :=
| StMatrixX1
| StMatrixX2
| StMatrixX4.

Definition stmatrix_num_count (n : stmatrix_num) : nat :=
  match n with
  | StMatrixX1 => 1
  | StMatrixX2 => 2
  | StMatrixX4 => 4
  end.

Definition stmatrix_num_rows (n : stmatrix_num) : nat :=
  8 * stmatrix_num_count n.

(** ** Lane-to-[(matrix, row, col)] mapping and its exact inverse

    In a 32-lane warp executing [stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16]:
    - Each lane [l < 32] holds [num] 32-bit registers [r[0] .. r[num - 1]].
    - Register [r[m]] packs two 16-bit halfwords: [half = 0] (bits 0..15) and
      [half = 1] (bits 16..31).
    - Normal ([trans = false]): [(m, l / 4, 2 * (l mod 4) + half)].
    - Transposed ([trans = true]): [(m, 2 * (l mod 4) + half, l / 4)]. *)

Definition stmatrix_elem_row (trans : bool) (lane half : nat) : nat :=
  if trans then 2 * (lane mod 4) + half else lane / 4.

Definition stmatrix_elem_col (trans : bool) (lane half : nat) : nat :=
  if trans then lane / 4 else 2 * (lane mod 4) + half.

Definition stmatrix_lane_to_mrc (trans : bool) (lane reg half : nat) : nat * nat * nat :=
  (reg, stmatrix_elem_row trans lane half, stmatrix_elem_col trans lane half).

Definition stmatrix_mrc_to_lrh (trans : bool) (m r c : nat) : nat * nat * nat :=
  if trans then (4 * c + r / 2, m, r mod 2)
  else (4 * r + c / 2, m, c mod 2).

Lemma stmatrix_rc_bounds : forall trans lane half,
  lane < 32 -> half < 2 ->
  stmatrix_elem_row trans lane half < 8 /\ stmatrix_elem_col trans lane half < 8.
Proof.
  intros trans lane half Hl Hh.
  unfold stmatrix_elem_row, stmatrix_elem_col.
  pose proof (Nat.div_mod lane 4 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound lane 4 ltac:(lia)) as Hmod.
  destruct trans; lia.
Qed.

Lemma stmatrix_lane_to_mrc_bounds : forall trans num lane reg half,
  lane < 32 -> reg < stmatrix_num_count num -> half < 2 ->
  let '(m, r, c) := stmatrix_lane_to_mrc trans lane reg half in
  m < stmatrix_num_count num /\ r < 8 /\ c < 8.
Proof.
  intros trans num lane reg half Hl Hreg Hh.
  unfold stmatrix_lane_to_mrc, stmatrix_elem_row, stmatrix_elem_col.
  pose proof (Nat.div_mod lane 4 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound lane 4 ltac:(lia)) as Hmod.
  destruct trans; lia.
Qed.

Lemma stmatrix_lrh_mrc_lrh : forall trans lane reg half,
  lane < 32 -> half < 2 ->
  let '(m, r, c) := stmatrix_lane_to_mrc trans lane reg half in
  stmatrix_mrc_to_lrh trans m r c = (lane, reg, half).
Proof.
  intros trans lane reg half Hl Hh.
  unfold stmatrix_lane_to_mrc, stmatrix_mrc_to_lrh, stmatrix_elem_row, stmatrix_elem_col.
  pose proof (Nat.div_mod lane 4 ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound lane 4 ltac:(lia)) as Hmod.
  assert (Hdiv2 : (2 * (lane mod 4) + half) / 2 = lane mod 4).
  { replace (2 * (lane mod 4) + half) with (half + (lane mod 4) * 2) by lia.
    rewrite Nat.div_add, Nat.div_small by lia. lia. }
  assert (Hmod2 : (2 * (lane mod 4) + half) mod 2 = half).
  { replace (2 * (lane mod 4) + half) with (half + (lane mod 4) * 2) by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
  destruct trans; rewrite Hdiv2, Hmod2; f_equal; f_equal; lia.
Qed.

Lemma stmatrix_mrc_lrh_mrc : forall trans m r c,
  r < 8 -> c < 8 ->
  let '(lane, reg, half) := stmatrix_mrc_to_lrh trans m r c in
  lane < 32 /\ half < 2 /\ stmatrix_lane_to_mrc trans lane reg half = (m, r, c).
Proof.
  intros trans m r c Hr Hc.
  unfold stmatrix_mrc_to_lrh, stmatrix_lane_to_mrc, stmatrix_elem_row, stmatrix_elem_col.
  destruct trans.
  - pose proof (Nat.div_mod r 2 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound r 2 ltac:(lia)) as Hmod.
    assert (Hl : 4 * c + r / 2 < 32) by lia.
    assert (Hdiv4 : (4 * c + r / 2) / 4 = c).
    { replace (4 * c + r / 2) with (r / 2 + c * 4) by lia.
      rewrite Nat.div_add, Nat.div_small by lia. lia. }
    assert (Hmod4 : (4 * c + r / 2) mod 4 = r / 2).
    { replace (4 * c + r / 2) with (r / 2 + c * 4) by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Hdiv4, Hmod4. f_equal; f_equal; lia.
  - pose proof (Nat.div_mod c 2 ltac:(lia)) as Hdm.
    pose proof (Nat.mod_upper_bound c 2 ltac:(lia)) as Hmod.
    assert (Hl : 4 * r + c / 2 < 32) by lia.
    assert (Hdiv4 : (4 * r + c / 2) / 4 = r).
    { replace (4 * r + c / 2) with (c / 2 + r * 4) by lia.
      rewrite Nat.div_add, Nat.div_small by lia. lia. }
    assert (Hmod4 : (4 * r + c / 2) mod 4 = c / 2).
    { replace (4 * r + c / 2) with (c / 2 + r * 4) by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    repeat split; try lia.
    rewrite Hdiv4, Hmod4. f_equal; lia.
Qed.

Theorem stmatrix_lane_to_mrc_injective : forall trans l1 rg1 h1 l2 rg2 h2,
  l1 < 32 -> h1 < 2 -> l2 < 32 -> h2 < 2 ->
  stmatrix_lane_to_mrc trans l1 rg1 h1 = stmatrix_lane_to_mrc trans l2 rg2 h2 ->
  l1 = l2 /\ rg1 = rg2 /\ h1 = h2.
Proof.
  intros trans l1 rg1 h1 l2 rg2 h2 Hl1 Hh1 Hl2 Hh2 Heq.
  pose proof (stmatrix_lrh_mrc_lrh trans l1 rg1 h1 Hl1 Hh1) as Hinv1.
  pose proof (stmatrix_lrh_mrc_lrh trans l2 rg2 h2 Hl2 Hh2) as Hinv2.
  destruct (stmatrix_lane_to_mrc trans l1 rg1 h1) as [[m1 r1] c1] eqn:E1.
  destruct (stmatrix_lane_to_mrc trans l2 rg2 h2) as [[m2 r2] c2] eqn:E2.
  inversion Heq; subst.
  rewrite Hinv1 in Hinv2. inversion Hinv2; auto.
Qed.

(** ** Halfword packing/unpacking in 32-bit registers *)

Open Scope Z_scope.

Definition pack_b16x2 (lo hi : Z) : Z :=
  lo mod 65536 + 65536 * (hi mod 65536).

Definition unpack_b16_lo (w : Z) : Z := w mod 65536.
Definition unpack_b16_hi (w : Z) : Z := (w / 65536) mod 65536.

Definition unpack_b16 (w : Z) (half : nat) : Z :=
  if Nat.eqb half 0 then unpack_b16_lo w else unpack_b16_hi w.

Lemma pack_unpack_b16x2 : forall w,
  pack_b16x2 (unpack_b16 w 0) (unpack_b16 w 1) = w mod 4294967296.
Proof.
  intros w.
  unfold pack_b16x2, unpack_b16, unpack_b16_lo, unpack_b16_hi.
  cbn [Nat.eqb].
  rewrite !Z.mod_mod by lia.
  pose proof (Z.div_mod w 65536 ltac:(lia)) as H1.
  pose proof (Z.div_mod (w / 65536) 65536 ltac:(lia)) as H2.
  pose proof (Z.mod_pos_bound w 65536 ltac:(lia)) as B1.
  pose proof (Z.mod_pos_bound (w / 65536) 65536 ltac:(lia)) as B2.
  assert (Ew : w = (w mod 65536 + 65536 * ((w / 65536) mod 65536)) +
                   ((w / 65536) / 65536) * 4294967296) by lia.
  rewrite Ew at 3.
  rewrite Z.mod_add by lia.
  symmetry. apply Z.mod_small. lia.
Qed.

Lemma pack_unpack_b16x2_u32 : forall w,
  0 <= w < 4294967296 ->
  pack_b16x2 (unpack_b16 w 0) (unpack_b16 w 1) = w.
Proof.
  intros w Hw. rewrite pack_unpack_b16x2. apply Z.mod_small; exact Hw.
Qed.

Lemma unpack_b16_lo_pack : forall lo hi,
  unpack_b16 (pack_b16x2 lo hi) 0 = lo mod 65536.
Proof.
  intros lo hi. unfold unpack_b16, unpack_b16_lo, pack_b16x2; cbn [Nat.eqb].
  rewrite Z.mul_comm, Z.mod_add by lia.
  rewrite Z.mod_mod by lia. reflexivity.
Qed.

Lemma unpack_b16_hi_pack : forall lo hi,
  unpack_b16 (pack_b16x2 lo hi) 1 = hi mod 65536.
Proof.
  intros lo hi. unfold unpack_b16, unpack_b16_hi, pack_b16x2; cbn [Nat.eqb].
  pose proof (Z.mod_pos_bound lo 65536 ltac:(lia)).
  rewrite Z.mul_comm, Z.div_add by lia.
  rewrite Z.div_small by lia.
  rewrite Z.add_0_l, Z.mod_mod by lia. reflexivity.
Qed.

(** ** 128-byte swizzle SMEM addressing and 16-byte row-pointer alignment *)

Definition stmatrix_swizzle128 (addr : Z) : Z :=
  wg_xor_swizzle 3 addr.

Definition stmatrix_smem_addr (base : Z) (row col : nat) : Z :=
  stmatrix_swizzle128 (base + 128 * Z.of_nat row + 2 * Z.of_nat col).

(** Alignment and disjointness requirements on the [8 * num] row pointers
    supplied by warp lanes [0 .. 8 * num - 1]. *)
Definition stmatrix_row_aligned (p : Z) : Prop :=
  0 <= p /\ p mod 16 = 0.

Definition stmatrix_row_ptrs_valid (num : stmatrix_num) (row_ptrs : nat -> Z) : Prop :=
  (forall t, (t < stmatrix_num_rows num)%nat -> stmatrix_row_aligned (row_ptrs t)) /\
  (forall t1 t2,
    (t1 < stmatrix_num_rows num)%nat -> (t2 < stmatrix_num_rows num)%nat ->
    t1 <> t2 -> Z.abs (row_ptrs t1 - row_ptrs t2) >= 16).

(** Byte address written (or read) by [(lane, reg, half)] under row-pointer table [row_ptrs]. *)
Definition stmatrix_write_addr (trans : bool) (row_ptrs : nat -> Z) (lane reg half : nat) : Z :=
  let '(m, r, c) := stmatrix_lane_to_mrc trans lane reg half in
  row_ptrs (8 * m + r)%nat + 2 * Z.of_nat c.

(** Bitwise properties of 128-byte swizzle [Swizzle<3,4,3>]:
    XORing bits [4..6] with bits [7..9] preserves bits [0..3] and [7..],
    is involutive (hence bijective), preserves 16-byte alignment, and commutes
    with adding any intra-row offset in [0..15]. *)

Lemma stmatrix_swizzle128_nonneg : forall a,
  0 <= a -> 0 <= stmatrix_swizzle128 a.
Proof.
  intros a Ha. unfold stmatrix_swizzle128, wg_xor_swizzle.
  apply Z.lxor_nonneg. split; intros _; [|exact Ha].
  pose proof (Z.mod_pos_bound (a / 128) (2 ^ 3) ltac:(lia)). lia.
Qed.

Lemma stmatrix_swizzle128_div128 : forall a,
  0 <= a -> stmatrix_swizzle128 a / 128 = a / 128.
Proof.
  intros a Ha. unfold stmatrix_swizzle128, wg_xor_swizzle.
  set (m := ((a / 128) mod 2 ^ 3) * 16).
  assert (Hm : 0 <= m < 128).
  { unfold m. pose proof (Z.mod_pos_bound (a / 128) (2 ^ 3) ltac:(lia)). lia. }
  rewrite <- !Z.shiftr_div_pow2 with (n := 7) by lia.
  rewrite Z.shiftr_lxor.
  assert (Hz : Z.shiftr m 7 = 0).
  { rewrite Z.shiftr_div_pow2 by lia. apply Z.div_small. lia. }
  rewrite Hz, Z.lxor_0_r. reflexivity.
Qed.

Theorem stmatrix_swizzle128_involutive : forall a,
  0 <= a -> stmatrix_swizzle128 (stmatrix_swizzle128 a) = a.
Proof.
  intros a Ha. unfold stmatrix_swizzle128 at 1. unfold wg_xor_swizzle.
  rewrite stmatrix_swizzle128_div128 by exact Ha.
  unfold stmatrix_swizzle128, wg_xor_swizzle.
  rewrite Z.lxor_assoc, Z.lxor_nilpotent, Z.lxor_0_r. reflexivity.
Qed.

Theorem stmatrix_swizzle128_injective : forall a1 a2,
  0 <= a1 -> 0 <= a2 ->
  stmatrix_swizzle128 a1 = stmatrix_swizzle128 a2 -> a1 = a2.
Proof.
  intros a1 a2 H1 H2 Heq.
  rewrite <- (stmatrix_swizzle128_involutive a1 H1),
          <- (stmatrix_swizzle128_involutive a2 H2), Heq.
  reflexivity.
Qed.

Lemma stmatrix_swizzle128_mod16 : forall a,
  0 <= a -> (stmatrix_swizzle128 a) mod 16 = a mod 16.
Proof.
  intros a Ha. unfold stmatrix_swizzle128, wg_xor_swizzle.
  set (m := ((a / 128) mod 2 ^ 3) * 16).
  assert (Hbits : forall k, 0 <= k < 4 -> Z.testbit m k = false).
  { intros k Hk. unfold m.
    change 16 with (2 ^ 4). rewrite <- Z.shiftl_mul_pow2 by lia.
    rewrite Z.shiftl_spec_low by lia. reflexivity. }
  assert (Heq : Z.land (Z.lxor a m) (Z.ones 4) = Z.land a (Z.ones 4)).
  { apply Z.bits_inj'. intros k Hk. rewrite !Z.land_spec, Z.lxor_spec.
    destruct (Z_lt_ge_dec k 4) as [Hlt|Hge].
    - rewrite Hbits by lia. rewrite xorb_false_r. reflexivity.
    - rewrite Z.ones_spec_high by lia. rewrite !andb_false_r. reflexivity. }
  rewrite !Z.land_ones in Heq by lia.
  change (2 ^ 4) with 16 in Heq. exact Heq.
Qed.

Lemma stmatrix_swizzle128_align16 : forall a,
  stmatrix_row_aligned a -> stmatrix_row_aligned (stmatrix_swizzle128 a).
Proof.
  intros a [Ha Hmod]. split.
  - apply stmatrix_swizzle128_nonneg; exact Ha.
  - rewrite stmatrix_swizzle128_mod16 by exact Ha. exact Hmod.
Qed.

(** Key hardware correspondence lemma: adding an intra-row byte offset [0 <= off < 16]
    to a 16-byte-aligned swizzled row pointer produces the exact 128-byte swizzled
    address of [row_addr + off]. *)
Theorem stmatrix_swizzle128_row_add : forall row_addr off,
  stmatrix_row_aligned row_addr -> 0 <= off < 16 ->
  stmatrix_swizzle128 (row_addr + off) = stmatrix_swizzle128 row_addr + off.
Proof.
  intros row_addr off [Ha Hmod] Hoff.
  assert (Hdiv128 : (row_addr + off) / 128 = row_addr / 128).
  { pose proof (Z.div_mod row_addr 128 ltac:(lia)) as H128.
    pose proof (Z.mod_pos_bound row_addr 128 ltac:(lia)) as B128.
    assert (Hr16 : (row_addr mod 128) mod 16 = 0).
    { rewrite H128 in Hmod.
      replace (128 * (row_addr / 128) + row_addr mod 128)
        with (row_addr mod 128 + (8 * (row_addr / 128)) * 16) in Hmod by lia.
      rewrite Z.mod_add in Hmod by lia. exact Hmod. }
    assert (Hrm : row_addr mod 128 <= 112).
    { pose proof (Z.div_mod (row_addr mod 128) 16 ltac:(lia)). lia. }
    replace (row_addr + off) with ((row_addr mod 128 + off) + (row_addr / 128) * 128) by lia.
    rewrite Z.div_add, Z.div_small by lia. lia. }
  unfold stmatrix_swizzle128, wg_xor_swizzle.
  rewrite Hdiv128.
  set (sw := ((row_addr / 128) mod 2 ^ 3) * 16).
  assert (Hsw_nonneg : 0 <= sw).
  { unfold sw. pose proof (Z.mod_pos_bound (row_addr / 128) (2 ^ 3) ltac:(lia)). lia. }
  assert (Hsw_mod : sw mod 16 = 0).
  { unfold sw. apply Z.mod_mul. lia. }
  assert (Hadd_xor : forall x, 0 <= x -> x mod 16 = 0 -> x + off = Z.lxor x off).
  { intros x Hx Hxm. apply Z.add_nocarry_lxor.
    apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
    destruct (Z_lt_ge_dec k 4) as [Hlt|Hge].
    - assert (Hxb : Z.testbit x k = false).
      { assert (Ex : x = (x / 16) * 16) by (pose proof (Z.div_mod x 16 ltac:(lia)); lia).
        rewrite Ex. change 16 with (2 ^ 4). rewrite <- Z.shiftl_mul_pow2 by lia.
        apply Z.shiftl_spec_low; lia. }
      rewrite Hxb; reflexivity.
    - assert (Hob : Z.testbit off k = false).
      { apply Z.bits_above_log2; [lia|].
        destruct (Z.eq_dec off 0) as [->|Hnz]; [cbn; lia|].
        assert (Hlg : Z.log2 off < 4) by (apply Z.log2_lt_pow2; lia). lia. }
      rewrite Hob, andb_false_r; reflexivity. }
  assert (Hxor_mod : (Z.lxor row_addr sw) mod 16 = 0).
  { change (Z.lxor row_addr sw) with (stmatrix_swizzle128 row_addr).
    rewrite stmatrix_swizzle128_mod16 by exact Ha. exact Hmod. }
  assert (Hxor_nonneg : 0 <= Z.lxor row_addr sw).
  { apply Z.lxor_nonneg; split; intros _; assumption. }
  rewrite (Hadd_xor row_addr Ha Hmod), (Hadd_xor (Z.lxor row_addr sw) Hxor_nonneg Hxor_mod).
  rewrite !Z.lxor_assoc, (Z.lxor_comm off sw). reflexivity.
Qed.

(** ** Exact injectivity and zero intra-warp SMEM write-write races *)

Theorem stmatrix_no_write_race : forall num trans row_ptrs l1 rg1 h1 l2 rg2 h2,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (l1 < 32)%nat -> (rg1 < stmatrix_num_count num)%nat -> (h1 < 2)%nat ->
  (l2 < 32)%nat -> (rg2 < stmatrix_num_count num)%nat -> (h2 < 2)%nat ->
  Z.abs (stmatrix_write_addr trans row_ptrs l1 rg1 h1 -
         stmatrix_write_addr trans row_ptrs l2 rg2 h2) < 2 ->
  l1 = l2 /\ rg1 = rg2 /\ h1 = h2.
Proof.
  intros num trans row_ptrs l1 rg1 h1 l2 rg2 h2 [Halign Hdisj] Hl1 Hrg1 Hh1 Hl2 Hrg2 Hh2 Hclose.
  unfold stmatrix_write_addr in Hclose.
  pose proof (stmatrix_lane_to_mrc_bounds trans num l1 rg1 h1 Hl1 Hrg1 Hh1) as Hb1.
  pose proof (stmatrix_lane_to_mrc_bounds trans num l2 rg2 h2 Hl2 Hrg2 Hh2) as Hb2.
  destruct (stmatrix_lane_to_mrc trans l1 rg1 h1) as [[m1 r1] c1] eqn:E1.
  destruct (stmatrix_lane_to_mrc trans l2 rg2 h2) as [[m2 r2] c2] eqn:E2.
  destruct Hb1 as [Hm1 [Hr1 Hc1]]. destruct Hb2 as [Hm2 [Hr2 Hc2]].
  assert (Ht1 : (8 * m1 + r1 < stmatrix_num_rows num)%nat) by (unfold stmatrix_num_rows; lia).
  assert (Ht2 : (8 * m2 + r2 < stmatrix_num_rows num)%nat) by (unfold stmatrix_num_rows; lia).
  destruct (Nat.eq_dec (8 * m1 + r1)%nat (8 * m2 + r2)%nat) as [Hrow_eq|Hrow_ne].
  - rewrite Hrow_eq in Hclose.
    assert (Hc_eq : c1 = c2) by lia.
    assert (Hm_eq : m1 = m2) by lia.
    assert (Hr_eq : r1 = r2) by lia.
    subst m2 r2 c2.
    apply (stmatrix_lane_to_mrc_injective trans l1 rg1 h1 l2 rg2 h2 Hl1 Hh1 Hl2 Hh2).
    rewrite E1, E2. reflexivity.
  - specialize (Hdisj _ _ Ht1 Ht2 Hrow_ne). lia.
Qed.

Corollary stmatrix_write_addr_injective : forall num trans row_ptrs l1 rg1 h1 l2 rg2 h2,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (l1 < 32)%nat -> (rg1 < stmatrix_num_count num)%nat -> (h1 < 2)%nat ->
  (l2 < 32)%nat -> (rg2 < stmatrix_num_count num)%nat -> (h2 < 2)%nat ->
  stmatrix_write_addr trans row_ptrs l1 rg1 h1 =
  stmatrix_write_addr trans row_ptrs l2 rg2 h2 ->
  l1 = l2 /\ rg1 = rg2 /\ h1 = h2.
Proof.
  intros num trans row_ptrs l1 rg1 h1 l2 rg2 h2 Hval Hl1 Hrg1 Hh1 Hl2 Hrg2 Hh2 Heq.
  eapply stmatrix_no_write_race; eauto. rewrite Heq. lia.
Qed.

(** ** Canonical 128-byte swizzled SMEM tile placement for [x1], [x2], [x4]

    In a 128-byte-wide row-major [.b16] shared-memory tile (64 halfwords per row,
    8 column-blocks of 16 bytes each), matrix [m] sits at row offset [m_row m]
    and 16-byte column-block [m_col m < 8]:
    - Canonical [x1]: [8x8] at [(0, 0)]
    - Canonical [x2]: [16x8] ([m=0] at [(0,0)], [m=1] at [(8,0)]) matching [wgmma] D layout
    - Canonical [x4]: [16x16] ([m=0:(0,0)], [m=1:(8,0)], [m=2:(0,1)], [m=3:(8,1)]) *)

Definition stmatrix_canon_row_off (m : nat) : nat := (8 * (m mod 2))%nat.
Definition stmatrix_canon_col_blk (m : nat) : nat := (m / 2)%nat.

Definition stmatrix_sw128_row_ptrs (base : Z) (m_row m_col_blk : nat -> nat) (t : nat) : Z :=
  let m := (t / 8)%nat in
  let r := (t mod 8)%nat in
  stmatrix_smem_addr base (m_row m + r)%nat (8 * m_col_blk m)%nat.

Lemma stmatrix_sw128_row_ptrs_valid : forall num base m_row m_col_blk,
  stmatrix_row_aligned base ->
  (forall m, (m < stmatrix_num_count num)%nat -> (m_col_blk m < 8)%nat) ->
  (forall m1 r1 m2 r2,
    (m1 < stmatrix_num_count num)%nat -> (r1 < 8)%nat ->
    (m2 < stmatrix_num_count num)%nat -> (r2 < 8)%nat ->
    ((m_row m1 + r1 = m_row m2 + r2)%nat /\ m_col_blk m1 = m_col_blk m2) ->
    m1 = m2 /\ r1 = r2) ->
  stmatrix_row_ptrs_valid num (stmatrix_sw128_row_ptrs base m_row m_col_blk).
Proof.
  intros num base m_row m_col_blk [Hb Hbmod] Hcol Hinj.
  split.
  - intros t Ht. unfold stmatrix_sw128_row_ptrs, stmatrix_smem_addr.
    apply stmatrix_swizzle128_align16. split; [lia|].
    replace (base + 128 * Z.of_nat (m_row (t / 8)%nat + t mod 8)%nat + 2 * Z.of_nat (8 * m_col_blk (t / 8)%nat)%nat)
      with (base + (8 * Z.of_nat (m_row (t / 8)%nat + t mod 8)%nat + Z.of_nat (m_col_blk (t / 8)%nat)) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hbmod.
  - intros t1 t2 Ht1 Ht2 Hne.
    unfold stmatrix_sw128_row_ptrs, stmatrix_smem_addr.
    set (p1 := stmatrix_swizzle128 (base + 128 * Z.of_nat (m_row (t1 / 8)%nat + t1 mod 8)%nat +
                                    2 * Z.of_nat (8 * m_col_blk (t1 / 8)%nat)%nat)).
    set (p2 := stmatrix_swizzle128 (base + 128 * Z.of_nat (m_row (t2 / 8)%nat + t2 mod 8)%nat +
                                    2 * Z.of_nat (8 * m_col_blk (t2 / 8)%nat)%nat)).
    assert (Ha1 : stmatrix_row_aligned p1).
    { unfold p1. apply stmatrix_swizzle128_align16. split; [lia|].
      replace (base + 128 * Z.of_nat (m_row (t1 / 8)%nat + t1 mod 8)%nat + 2 * Z.of_nat (8 * m_col_blk (t1 / 8)%nat)%nat)
        with (base + (8 * Z.of_nat (m_row (t1 / 8)%nat + t1 mod 8)%nat + Z.of_nat (m_col_blk (t1 / 8)%nat)) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hbmod. }
    assert (Ha2 : stmatrix_row_aligned p2).
    { unfold p2. apply stmatrix_swizzle128_align16. split; [lia|].
      replace (base + 128 * Z.of_nat (m_row (t2 / 8)%nat + t2 mod 8)%nat + 2 * Z.of_nat (8 * m_col_blk (t2 / 8)%nat)%nat)
        with (base + (8 * Z.of_nat (m_row (t2 / 8)%nat + t2 mod 8)%nat + Z.of_nat (m_col_blk (t2 / 8)%nat)) * 16) by lia.
      rewrite Z.mod_add by lia. exact Hbmod. }
    assert (Hp_ne : p1 <> p2).
    { intro Heq. unfold p1, p2 in Heq.
      apply stmatrix_swizzle128_injective in Heq; try lia.
      pose proof (Nat.div_mod t1 8 ltac:(lia)).
      pose proof (Nat.div_mod t2 8 ltac:(lia)).
      assert (Hm1 : (t1 / 8 < stmatrix_num_count num)%nat) by (unfold stmatrix_num_rows in Ht1; lia).
      assert (Hm2 : (t2 / 8 < stmatrix_num_count num)%nat) by (unfold stmatrix_num_rows in Ht2; lia).
      assert (Hr1 : (t1 mod 8 < 8)%nat) by (apply Nat.mod_upper_bound; lia).
      assert (Hr2 : (t2 mod 8 < 8)%nat) by (apply Nat.mod_upper_bound; lia).
      specialize (Hcol (t1 / 8)%nat Hm1) as Hc1.
      specialize (Hcol (t2 / 8)%nat Hm2) as Hc2.
      assert (Hrow_col : (m_row (t1 / 8)%nat + t1 mod 8 = m_row (t2 / 8)%nat + t2 mod 8)%nat /\
                         m_col_blk (t1 / 8)%nat = m_col_blk (t2 / 8)%nat) by lia.
      destruct (Hinj _ _ _ _ Hm1 Hr1 Hm2 Hr2 Hrow_col) as [Em Er].
      pose proof (Nat.div_mod t1 8 ltac:(lia)).
      pose proof (Nat.div_mod t2 8 ltac:(lia)).
      lia. }
    destruct Ha1 as [_ Hm1]. destruct Ha2 as [_ Hm2].
    pose proof (Z.div_mod p1 16 ltac:(lia)).
    pose proof (Z.div_mod p2 16 ltac:(lia)).
    lia.
Qed.

Theorem stmatrix_sw128_write_addr_eq : forall base m_row m_col_blk trans lane reg half,
  stmatrix_row_aligned base ->
  (lane < 32)%nat -> (half < 2)%nat ->
  let '(m, r, c) := stmatrix_lane_to_mrc trans lane reg half in
  stmatrix_write_addr trans (stmatrix_sw128_row_ptrs base m_row m_col_blk) lane reg half =
  stmatrix_smem_addr base (m_row m + r)%nat (8 * m_col_blk m + c)%nat.
Proof.
  intros base m_row m_col_blk trans lane reg half [Hb Hbmod] Hl Hh.
  unfold stmatrix_write_addr, stmatrix_lane_to_mrc, stmatrix_sw128_row_ptrs, stmatrix_smem_addr.
  pose proof (stmatrix_rc_bounds trans lane half Hl Hh) as [Hr Hc].
  set (r := stmatrix_elem_row trans lane half) in *.
  set (c := stmatrix_elem_col trans lane half) in *.
  assert (Hdiv8 : ((8 * reg + r) / 8 = reg)%nat).
  { replace (8 * reg + r)%nat with (r + reg * 8)%nat by lia.
    rewrite Nat.div_add, Nat.div_small by lia. lia. }
  assert (Hmod8 : ((8 * reg + r) mod 8 = r)%nat).
  { replace (8 * reg + r)%nat with (r + reg * 8)%nat by lia.
    rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
  rewrite Hdiv8, Hmod8.
  rewrite <- stmatrix_swizzle128_row_add.
  - f_equal. lia.
  - split; [lia|].
    replace (base + 128 * Z.of_nat (m_row reg + r)%nat + 2 * Z.of_nat (8 * m_col_blk reg)%nat)
      with (base + (8 * Z.of_nat (m_row reg + r)%nat + Z.of_nat (m_col_blk reg)) * 16) by lia.
    rewrite Z.mod_add by lia. exact Hbmod.
  - lia.
Qed.

Theorem stmatrix_canon_sw128_valid : forall num base,
  stmatrix_row_aligned base ->
  stmatrix_row_ptrs_valid num (stmatrix_sw128_row_ptrs base stmatrix_canon_row_off stmatrix_canon_col_blk).
Proof.
  intros num base Hbase.
  apply stmatrix_sw128_row_ptrs_valid; [exact Hbase| |].
  - intros m Hm. unfold stmatrix_canon_col_blk.
    pose proof (Nat.div_mod m 2 ltac:(lia)). destruct num; cbn in Hm; lia.
  - intros m1 r1 m2 r2 Hm1 Hr1 Hm2 Hr2 [Hrow Hcol].
    unfold stmatrix_canon_row_off, stmatrix_canon_col_blk in *.
    pose proof (Nat.div_mod m1 2 ltac:(lia)).
    pose proof (Nat.div_mod m2 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound m1 2 ltac:(lia)).
    pose proof (Nat.mod_upper_bound m2 2 ltac:(lia)).
    lia.
Qed.

Theorem stmatrix_sw128_no_write_race : forall num base trans l1 rg1 h1 l2 rg2 h2,
  stmatrix_row_aligned base ->
  (l1 < 32)%nat -> (rg1 < stmatrix_num_count num)%nat -> (h1 < 2)%nat ->
  (l2 < 32)%nat -> (rg2 < stmatrix_num_count num)%nat -> (h2 < 2)%nat ->
  Z.abs (stmatrix_write_addr trans
           (stmatrix_sw128_row_ptrs base stmatrix_canon_row_off stmatrix_canon_col_blk) l1 rg1 h1 -
         stmatrix_write_addr trans
           (stmatrix_sw128_row_ptrs base stmatrix_canon_row_off stmatrix_canon_col_blk) l2 rg2 h2) < 2 ->
  l1 = l2 /\ rg1 = rg2 /\ h1 = h2.
Proof.
  intros num base trans l1 rg1 h1 l2 rg2 h2 Hbase.
  eapply stmatrix_no_write_race.
  apply stmatrix_canon_sw128_valid; exact Hbase.
Qed.

(** ** Reference semantics and exact [stmatrix] <-> [ldmatrix] round-trip *)

(** Shared memory modeled as a map from 2-byte-aligned SMEM byte address to 16-bit halfword. *)
Definition smem_b16 : Type := Z -> Z.

Definition stmatrix_all_entries (num : stmatrix_num) : list (nat * nat * nat) :=
  flat_map (fun lane =>
    flat_map (fun reg => [(lane, reg, 0%nat); (lane, reg, 1%nat)])
      (seq 0 (stmatrix_num_count num)))
    (seq 0 32).

Lemma in_stmatrix_all_entries : forall num lane reg half,
  In (lane, reg, half) (stmatrix_all_entries num) <->
  (lane < 32)%nat /\ (reg < stmatrix_num_count num)%nat /\ (half < 2)%nat.
Proof.
  intros num lane reg half. unfold stmatrix_all_entries.
  rewrite in_flat_map. split.
  - intros [l [Hl Hin]]. apply in_seq in Hl.
    rewrite in_flat_map in Hin. destruct Hin as [rg [Hrg Hh]].
    apply in_seq in Hrg. cbn in Hh.
    destruct Hh as [E|[E|[]]]; inversion E; subst; lia.
  - intros [Hl [Hrg Hh]]. exists lane. split; [apply in_seq; lia|].
    rewrite in_flat_map. exists reg. split; [apply in_seq; lia|].
    cbn. assert (half = 0%nat \/ half = 1%nat) by lia.
    destruct H as [->| ->]; auto.
Qed.

Definition stmatrix_apply_entry (trans : bool) (row_ptrs : nat -> Z) (regs : nat -> nat -> Z)
    (mem : smem_b16) (entry : nat * nat * nat) : smem_b16 :=
  let '(lane, reg, half) := entry in
  let addr := stmatrix_write_addr trans row_ptrs lane reg half in
  fun a => if Z.eqb a addr then unpack_b16 (regs lane reg) half else mem a.

Definition stmatrix_spec (num : stmatrix_num) (trans : bool) (row_ptrs : nat -> Z)
    (regs : nat -> nat -> Z) (mem : smem_b16) : smem_b16 :=
  fold_left (stmatrix_apply_entry trans row_ptrs regs) (stmatrix_all_entries num) mem.

Definition ldmatrix_spec (trans : bool) (row_ptrs : nat -> Z) (mem : smem_b16)
    (lane reg : nat) : Z :=
  pack_b16x2
    (mem (stmatrix_write_addr trans row_ptrs lane reg 0))
    (mem (stmatrix_write_addr trans row_ptrs lane reg 1)).

Lemma stmatrix_fold_preserves_other : forall trans row_ptrs regs entries mem a,
  (forall lane reg half, In (lane, reg, half) entries ->
    a <> stmatrix_write_addr trans row_ptrs lane reg half) ->
  fold_left (stmatrix_apply_entry trans row_ptrs regs) entries mem a = mem a.
Proof.
  intros trans row_ptrs regs entries.
  induction entries as [|[[l rg] h] rest IH]; intros mem a Hne; [reflexivity|].
  cbn [fold_left]. rewrite IH.
  - unfold stmatrix_apply_entry.
    assert (H1 : a <> stmatrix_write_addr trans row_ptrs l rg h) by (apply Hne; left; reflexivity).
    destruct (Z.eqb_spec a (stmatrix_write_addr trans row_ptrs l rg h)); [contradiction|reflexivity].
  - intros l' rg' h' Hin. apply Hne. right. exact Hin.
Qed.

Lemma stmatrix_fold_at_entry : forall num trans row_ptrs regs entries mem lane reg half,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (forall l rg h, In (l, rg, h) entries ->
    (l < 32)%nat /\ (rg < stmatrix_num_count num)%nat /\ (h < 2)%nat) ->
  In (lane, reg, half) entries ->
  fold_left (stmatrix_apply_entry trans row_ptrs regs) entries mem
    (stmatrix_write_addr trans row_ptrs lane reg half) =
  unpack_b16 (regs lane reg) half.
Proof.
  intros num trans row_ptrs regs entries.
  induction entries as [|[[l rg] h] rest IH]; intros mem lane reg half Hval Hbd Hin; [contradiction|].
  cbn [fold_left].
  assert (Hdec : forall x y : nat * nat * nat, {x = y} + {x <> y}).
  { intros [[a1 b1] c1] [[a2 b2] c2].
    destruct (Nat.eq_dec a1 a2), (Nat.eq_dec b1 b2), (Nat.eq_dec c1 c2);
      try (left; subst; reflexivity); right; intro Hc; inversion Hc; congruence. }
  destruct Hin as [Heq|Hrest].
  - inversion Heq; subst l rg h.
    destruct (in_dec Hdec (lane, reg, half) rest) as [Hin_r|Hnin_r].
    + apply (IH _ lane reg half Hval); [|exact Hin_r].
      intros l' rg' h' H'. apply Hbd; right; exact H'.
    + rewrite stmatrix_fold_preserves_other.
      * unfold stmatrix_apply_entry. rewrite Z.eqb_refl. reflexivity.
      * intros l' rg' h' H' Heq_addr.
        destruct (Hbd lane reg half (or_introl eq_refl)) as [Hl1 [Hrg1 Hh1]].
        destruct (Hbd l' rg' h' (or_intror H')) as [Hl2 [Hrg2 Hh2]].
        destruct (stmatrix_write_addr_injective num trans row_ptrs lane reg half l' rg' h'
                    Hval Hl1 Hrg1 Hh1 Hl2 Hrg2 Hh2 Heq_addr) as [-> [-> ->]].
        contradiction.
  - apply (IH _ lane reg half Hval); [|exact Hrest].
    intros l' rg' h' H'. apply Hbd; right; exact H'.
Qed.

Theorem stmatrix_spec_writes : forall num trans row_ptrs regs mem lane reg half,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat -> (half < 2)%nat ->
  stmatrix_spec num trans row_ptrs regs mem
    (stmatrix_write_addr trans row_ptrs lane reg half) =
  unpack_b16 (regs lane reg) half.
Proof.
  intros num trans row_ptrs regs mem lane reg half Hval Hl Hrg Hh.
  unfold stmatrix_spec.
  eapply stmatrix_fold_at_entry; [exact Hval| |].
  - intros l rg h Hin. apply in_stmatrix_all_entries in Hin. exact Hin.
  - apply in_stmatrix_all_entries. auto.
Qed.

Theorem stmatrix_spec_preserves_unwritten : forall num trans row_ptrs regs mem addr,
  (forall lane reg half,
    (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat -> (half < 2)%nat ->
    addr <> stmatrix_write_addr trans row_ptrs lane reg half) ->
  stmatrix_spec num trans row_ptrs regs mem addr = mem addr.
Proof.
  intros num trans row_ptrs regs mem addr Hne.
  unfold stmatrix_spec.
  apply stmatrix_fold_preserves_other.
  intros lane reg half Hin. apply in_stmatrix_all_entries in Hin.
  destruct Hin as [Hl [Hrg Hh]]. exact (Hne lane reg half Hl Hrg Hh).
Qed.

Theorem stmatrix_ldmatrix_spec_roundtrip : forall num trans row_ptrs regs mem lane reg,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat ->
  ldmatrix_spec trans row_ptrs (stmatrix_spec num trans row_ptrs regs mem) lane reg =
  (regs lane reg) mod 4294967296.
Proof.
  intros num trans row_ptrs regs mem lane reg Hval Hl Hrg.
  unfold ldmatrix_spec.
  rewrite (stmatrix_spec_writes num trans row_ptrs regs mem lane reg 0 Hval Hl Hrg ltac:(lia)).
  rewrite (stmatrix_spec_writes num trans row_ptrs regs mem lane reg 1 Hval Hl Hrg ltac:(lia)).
  apply pack_unpack_b16x2.
Qed.

Corollary stmatrix_ldmatrix_spec_roundtrip_u32 : forall num trans row_ptrs regs mem lane reg,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat ->
  0 <= regs lane reg < 4294967296 ->
  ldmatrix_spec trans row_ptrs (stmatrix_spec num trans row_ptrs regs mem) lane reg =
  regs lane reg.
Proof.
  intros num trans row_ptrs regs mem lane reg Hval Hl Hrg Hrng.
  rewrite (stmatrix_ldmatrix_spec_roundtrip num trans row_ptrs regs mem lane reg Hval Hl Hrg).
  apply Z.mod_small; exact Hrng.
Qed.

(** Cross-transpose correspondence: storing with [trans] and loading with [negb trans]
    transposes every 8x8 matrix between registers. *)
Theorem stmatrix_ldmatrix_cross_transpose : forall num trans row_ptrs regs mem lane reg half,
  stmatrix_row_ptrs_valid num row_ptrs ->
  (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat -> (half < 2)%nat ->
  let '(m, r, c) := stmatrix_lane_to_mrc (negb trans) lane reg half in
  let '(src_lane, src_reg, src_half) := stmatrix_mrc_to_lrh trans m r c in
  unpack_b16 (ldmatrix_spec (negb trans) row_ptrs (stmatrix_spec num trans row_ptrs regs mem) lane reg) half =
  unpack_b16 (regs src_lane src_reg) src_half.
Proof.
  intros num trans row_ptrs regs mem lane reg half Hval Hl Hrg Hh.
  pose proof (stmatrix_lane_to_mrc_bounds (negb trans) num lane reg half Hl Hrg Hh) as Hb.
  destruct (stmatrix_lane_to_mrc (negb trans) lane reg half) as [[m r] c] eqn:E1.
  destruct Hb as [Hm [Hr Hc]].
  pose proof (stmatrix_mrc_lrh_mrc trans m r c Hr Hc) as Hinv.
  destruct (stmatrix_mrc_to_lrh trans m r c) as [[sl srg] sh] eqn:E2.
  destruct Hinv as [Hsl [Hsh Emrc]].
  assert (Hsrg : (srg < stmatrix_num_count num)%nat).
  { unfold stmatrix_mrc_to_lrh in E2. destruct trans; inversion E2; subst; exact Hm. }
  assert (Haddr : stmatrix_write_addr (negb trans) row_ptrs lane reg half =
                  stmatrix_write_addr trans row_ptrs sl srg sh).
  { unfold stmatrix_write_addr. rewrite E1, Emrc. reflexivity. }
  unfold ldmatrix_spec.
  assert (Hh01 : half = 0%nat \/ half = 1%nat) by lia.
  destruct Hh01 as [->| ->].
  - rewrite unpack_b16_lo_pack, Haddr.
    rewrite (stmatrix_spec_writes num trans row_ptrs regs mem sl srg sh Hval Hsl Hsrg Hsh).
    unfold unpack_b16, unpack_b16_lo, unpack_b16_hi.
    destruct (Nat.eqb sh 0); apply Z.mod_mod; lia.
  - rewrite unpack_b16_hi_pack, Haddr.
    rewrite (stmatrix_spec_writes num trans row_ptrs regs mem sl srg sh Hval Hsl Hsrg Hsh).
    unfold unpack_b16, unpack_b16_lo, unpack_b16_hi.
    destruct (Nat.eqb sh 0); apply Z.mod_mod; lia.
Qed.

(** ** Conditional device premises (zero axioms)

    The device is an explicit parameter of theorems that rely on hardware
    conformance, never a global axiom. *)

Record stmatrix_call : Type := mk_stmatrix_call {
  stm_num : stmatrix_num;
  stm_trans : bool;
  stm_row_ptrs : nat -> Z;
  stm_regs : nat -> nat -> Z;
  stm_mem_in : smem_b16
}.

Record ldmatrix_call : Type := mk_ldmatrix_call {
  ldm_num : stmatrix_num;
  ldm_trans : bool;
  ldm_row_ptrs : nat -> Z;
  ldm_mem_in : smem_b16
}.

Definition stmatrix_device : Type := stmatrix_call -> smem_b16 -> Prop.
Definition ldmatrix_device : Type := ldmatrix_call -> (nat -> nat -> Z) -> Prop.

Definition ptx_stmatrix_conformance (device : stmatrix_device) : Prop :=
  forall call mem_out,
    stmatrix_row_ptrs_valid (stm_num call) (stm_row_ptrs call) ->
    device call mem_out ->
    forall addr,
      mem_out addr =
      stmatrix_spec (stm_num call) (stm_trans call) (stm_row_ptrs call)
        (stm_regs call) (stm_mem_in call) addr.

Definition ptx_ldmatrix_conformance (device : ldmatrix_device) : Prop :=
  forall call regs_out,
    stmatrix_row_ptrs_valid (ldm_num call) (ldm_row_ptrs call) ->
    device call regs_out ->
    forall lane reg,
      (lane < 32)%nat -> (reg < stmatrix_num_count (ldm_num call))%nat ->
      regs_out lane reg =
      ldmatrix_spec (ldm_trans call) (ldm_row_ptrs call) (ldm_mem_in call) lane reg.

(** The h100@v0 (sm_90a) conditional device premise for [stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16]. *)
Definition h100_stmatrix_conformance (device : stmatrix_device) : Prop :=
  ptx_stmatrix_conformance device.

(** The h100@v0 (sm_90a) conditional device premise for [ldmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16]. *)
Definition h100_ldmatrix_conformance (device : ldmatrix_device) : Prop :=
  ptx_ldmatrix_conformance device.

Theorem stmatrix_ldmatrix_roundtrip : forall st_dev ld_dev num trans row_ptrs regs mem_in mem_mid regs_out,
  h100_stmatrix_conformance st_dev ->
  h100_ldmatrix_conformance ld_dev ->
  stmatrix_row_ptrs_valid num row_ptrs ->
  st_dev (mk_stmatrix_call num trans row_ptrs regs mem_in) mem_mid ->
  ld_dev (mk_ldmatrix_call num trans row_ptrs mem_mid) regs_out ->
  forall lane reg,
    (lane < 32)%nat -> (reg < stmatrix_num_count num)%nat ->
    regs_out lane reg = (regs lane reg) mod 4294967296.
Proof.
  intros st_dev ld_dev num trans row_ptrs regs mem_in mem_mid regs_out
    Hst Hld Hval Hrun_st Hrun_ld lane reg Hl Hrg.
  pose proof (Hst (mk_stmatrix_call num trans row_ptrs regs mem_in) mem_mid Hval Hrun_st) as Hmem.
  pose proof (Hld (mk_ldmatrix_call num trans row_ptrs mem_mid) regs_out Hval Hrun_ld lane reg Hl Hrg) as Hreg_eq.
  cbn [stm_num stm_trans stm_row_ptrs stm_regs stm_mem_in] in Hmem.
  cbn [ldm_num ldm_trans ldm_row_ptrs ldm_mem_in] in Hreg_eq.
  rewrite Hreg_eq. unfold ldmatrix_spec.
  rewrite !Hmem.
  rewrite (stmatrix_spec_writes num trans row_ptrs regs mem_in lane reg 0 Hval Hl Hrg ltac:(lia)).
  rewrite (stmatrix_spec_writes num trans row_ptrs regs mem_in lane reg 1 Hval Hl Hrg ltac:(lia)).
  apply pack_unpack_b16x2.
Qed.
