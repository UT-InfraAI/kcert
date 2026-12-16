(** * Derived INT8 Tensor Core Theory for Ampere A100 and Hopper H100/GH200.

    Proves over [Kcert.Spec.target.MmaInt8Numerics]:
    - Exact signed/unsigned byte decoding bounds and packed u32 lane round-trips;
    - Two's-complement s32 wrapping identities and exact Z dot-product bounds;
    - Bijectivity and full cell coverage of Ampere [mma.sync.m16n8k32] A/B/D
      and Hopper [wgmma.m64nNk32] D register fragment lane maps;
    - Exact 32-term Z dot-product equivalence for single instructions;
    - Checked s32 overflow-freedom theorems for arbitrary K-depth chains;
    - Tight per-sign-pair safe K-depth thresholds starting from [acc0 = 0]
      (s8*s8: K <= 131071, s8*u8 / u8*s8: K <= 65792 (exact 65793),
       u8*u8: K <= 33025) together with explicit overflow witnesses.

    Zero custom axioms: every theorem is closed under the global context. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import MmaInt8Numerics.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Byte decoding and u32 lane packing bounds *)

Lemma int8_max_prod_values :
  int8_max_prod Int8Signed Int8Signed = 16384 /\
  int8_max_prod Int8Signed Int8Unsigned = 32640 /\
  int8_max_prod Int8Unsigned Int8Signed = 32640 /\
  int8_max_prod Int8Unsigned Int8Unsigned = 65025.
Proof. unfold int8_max_prod, int8_max_abs; repeat split; reflexivity. Qed.

Lemma decode_int8_s8_bounds : forall b,
  -128 <= decode_int8 Int8Signed b <= 127 /\
  Z.abs (decode_int8 Int8Signed b) <= 128.
Proof.
  intro b; unfold decode_int8.
  pose proof (Z.mod_pos_bound b 256 ltac:(lia)) as Hb.
  destruct (b mod 256 <? 128) eqn:Hlt;
    [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt]; lia.
Qed.

Lemma decode_int8_u8_bounds : forall b,
  0 <= decode_int8 Int8Unsigned b <= 255 /\
  Z.abs (decode_int8 Int8Unsigned b) <= 255.
Proof.
  intro b; unfold decode_int8.
  pose proof (Z.mod_pos_bound b 256 ltac:(lia)) as Hb; lia.
Qed.

Theorem decode_int8_bounds : forall s b,
  match s with
  | Int8Signed => -128 <= decode_int8 s b <= 127 /\ Z.abs (decode_int8 s b) <= 128
  | Int8Unsigned => 0 <= decode_int8 s b <= 255 /\ Z.abs (decode_int8 s b) <= 255
  end.
Proof.
  intros []; intro b; [apply decode_int8_s8_bounds | apply decode_int8_u8_bounds].
Qed.

Lemma decode_int8_abs_le : forall s b,
  Z.abs (decode_int8 s b) <= int8_max_abs s.
Proof.
  intros [] b; simpl;
    [apply decode_int8_s8_bounds | apply decode_int8_u8_bounds].
Qed.

Lemma decode_int8_mod256 : forall s b,
  decode_int8 s (b mod 256) = decode_int8 s b.
Proof.
  intros s b; unfold decode_int8; rewrite Z.mod_mod by lia; reflexivity.
Qed.

Lemma int8_prod_abs_bound : forall sa sb a b,
  Z.abs (decode_int8 sa a * decode_int8 sb b) <= int8_max_prod sa sb.
Proof.
  intros sa sb a b.
  rewrite Z.abs_mul; unfold int8_max_prod.
  pose proof (decode_int8_abs_le sa a) as Ha.
  pose proof (decode_int8_abs_le sb b) as Hb.
  assert (0 <= Z.abs (decode_int8 sa a)) by lia.
  assert (0 <= Z.abs (decode_int8 sb b)) by lia.
  nia.
Qed.

Lemma pack_u32_bytes_valid : forall b0 b1 b2 b3,
  u32_valid (pack_u32_bytes b0 b1 b2 b3).
Proof.
  intros b0 b1 b2 b3; unfold u32_valid, pack_u32_bytes.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  change (2 ^ 32) with 4294967296; lia.
Qed.

Lemma unpack_u32_byte_valid : forall w idx,
  byte_valid (unpack_u32_byte w idx).
Proof.
  intros w idx; unfold byte_valid, unpack_u32_byte.
  apply Z.mod_pos_bound; lia.
Qed.

Lemma unpack_pack_u32_byte_0 : forall b0 b1 b2 b3,
  unpack_u32_byte (pack_u32_bytes b0 b1 b2 b3) 0 = b0 mod 256.
Proof.
  intros b0 b1 b2 b3; unfold unpack_u32_byte, pack_u32_bytes.
  change (2 ^ (8 * 0)) with 1; rewrite Z.div_1_r.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  replace ((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256))
    with ((b0 mod 256) + ((b1 mod 256) + 256 * (b2 mod 256) + 65536 * (b3 mod 256)) * 256) by ring.
  rewrite Z.mod_add by lia; apply Z.mod_small; lia.
Qed.

Lemma unpack_pack_u32_byte_1 : forall b0 b1 b2 b3,
  unpack_u32_byte (pack_u32_bytes b0 b1 b2 b3) 1 = b1 mod 256.
Proof.
  intros b0 b1 b2 b3; unfold unpack_u32_byte, pack_u32_bytes.
  change (2 ^ (8 * 1)) with 256.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  replace ((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256))
    with ((b0 mod 256) + ((b1 mod 256) + 256 * (b2 mod 256) + 65536 * (b3 mod 256)) * 256) by ring.
  rewrite Z.div_add by lia; rewrite Z.div_small by lia; rewrite Z.add_0_l.
  replace ((b1 mod 256) + 256 * (b2 mod 256) + 65536 * (b3 mod 256))
    with ((b1 mod 256) + ((b2 mod 256) + 256 * (b3 mod 256)) * 256) by ring.
  rewrite Z.mod_add by lia; apply Z.mod_small; lia.
Qed.

Lemma unpack_pack_u32_byte_2 : forall b0 b1 b2 b3,
  unpack_u32_byte (pack_u32_bytes b0 b1 b2 b3) 2 = b2 mod 256.
Proof.
  intros b0 b1 b2 b3; unfold unpack_u32_byte, pack_u32_bytes.
  change (2 ^ (8 * 2)) with 65536.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  replace ((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256))
    with (((b0 mod 256) + 256 * (b1 mod 256)) + ((b2 mod 256) + 256 * (b3 mod 256)) * 65536) by ring.
  rewrite Z.div_add by lia; rewrite Z.div_small by lia; rewrite Z.add_0_l.
  replace ((b2 mod 256) + 256 * (b3 mod 256)) with ((b2 mod 256) + (b3 mod 256) * 256) by ring.
  rewrite Z.mod_add by lia; apply Z.mod_small; lia.
Qed.

Lemma unpack_pack_u32_byte_3 : forall b0 b1 b2 b3,
  unpack_u32_byte (pack_u32_bytes b0 b1 b2 b3) 3 = b3 mod 256.
Proof.
  intros b0 b1 b2 b3; unfold unpack_u32_byte, pack_u32_bytes.
  change (2 ^ (8 * 3)) with 16777216.
  pose proof (Z.mod_pos_bound b0 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b1 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b2 256 ltac:(lia)).
  pose proof (Z.mod_pos_bound b3 256 ltac:(lia)).
  replace ((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256) + 16777216 * (b3 mod 256))
    with (((b0 mod 256) + 256 * (b1 mod 256) + 65536 * (b2 mod 256)) + (b3 mod 256) * 16777216) by ring.
  rewrite Z.div_add by lia; rewrite Z.div_small by lia; rewrite Z.add_0_l.
  apply Z.mod_small; lia.
Qed.

Theorem decode_u32_lane_pack : forall s b0 b1 b2 b3 idx,
  0 <= idx < 4 ->
  decode_u32_lane s (pack_u32_bytes b0 b1 b2 b3) idx =
    decode_int8 s (if idx =? 0 then b0 else if idx =? 1 then b1 else if idx =? 2 then b2 else b3).
Proof.
  intros s b0 b1 b2 b3 idx Hidx.
  unfold decode_u32_lane.
  assert (idx = 0 \/ idx = 1 \/ idx = 2 \/ idx = 3) as Hcases by lia.
  destruct Hcases as [-> | [-> | [-> | ->]]]; simpl;
    [rewrite unpack_pack_u32_byte_0
    |rewrite unpack_pack_u32_byte_1
    |rewrite unpack_pack_u32_byte_2
    |rewrite unpack_pack_u32_byte_3];
    apply decode_int8_mod256.
Qed.

(** ** 2. Two's-complement s32 wrapping and dot-product bounds *)

Lemma wrap_s32_in_range : forall x, in_s32_range (wrap_s32 x).
Proof.
  intro x; unfold in_s32_range, wrap_s32, s32_min, s32_max, s32_modulus.
  pose proof (Z.mod_pos_bound x (2 ^ 32) ltac:(lia)) as Hmod.
  destruct (x mod 2 ^ 32 <? 2 ^ 31) eqn:Hlt;
    [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt];
    change (2 ^ 31) with 2147483648 in *;
    change (2 ^ 32) with 4294967296 in *; lia.
Qed.

Theorem wrap_s32_id : forall x,
  in_s32_range x -> wrap_s32 x = x.
Proof.
  intros x Hx; unfold in_s32_range, s32_min, s32_max in Hx.
  unfold wrap_s32, s32_modulus.
  change (2 ^ 31) with 2147483648 in *.
  change (2 ^ 32) with 4294967296 in *.
  destruct (Z_le_gt_dec 0 x) as [Hnonneg | Hneg].
  - rewrite Z.mod_small by lia.
    destruct (x <? 2147483648) eqn:Hlt;
      [reflexivity | apply Z.ltb_ge in Hlt; lia].
  - assert (Hmod : x mod 4294967296 = x + 4294967296).
    { replace x with ((x + 4294967296) + (-1) * 4294967296) at 1 by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hmod.
    destruct (x + 4294967296 <? 2147483648) eqn:Hlt;
      [apply Z.ltb_lt in Hlt; lia | lia].
Qed.

Lemma wrap_s32_mod_congruent : forall x,
  wrap_s32 x mod s32_modulus = x mod s32_modulus.
Proof.
  intro x; unfold wrap_s32.
  pose proof (Z.mod_pos_bound x s32_modulus ltac:(unfold s32_modulus; lia)).
  destruct (x mod s32_modulus <? 2 ^ 31) eqn:Hlt.
  - apply Z.mod_mod; unfold s32_modulus; lia.
  - replace (x mod s32_modulus - s32_modulus)
      with (x mod s32_modulus + (-1) * s32_modulus) by ring.
    rewrite Z.mod_add by (unfold s32_modulus; lia).
    apply Z.mod_mod; unfold s32_modulus; lia.
Qed.

Lemma wrap_s32_add_l : forall x y,
  wrap_s32 (wrap_s32 x + y) = wrap_s32 (x + y).
Proof.
  intros x y.
  assert (Hmod : (wrap_s32 x + y) mod s32_modulus = (x + y) mod s32_modulus).
  { rewrite Zplus_mod, wrap_s32_mod_congruent, <- Zplus_mod; reflexivity. }
  unfold wrap_s32 at 1 3; rewrite Hmod; reflexivity.
Qed.

Lemma wrap_s32_idem : forall x, wrap_s32 (wrap_s32 x) = wrap_s32 x.
Proof.
  intro x; apply wrap_s32_id; apply wrap_s32_in_range.
Qed.

Lemma int8_dot_range_split : forall sa sb k0 k1 k2 a b,
  int8_dot_range_Z sa sb k0 (k1 + k2) a b =
  int8_dot_range_Z sa sb k0 k1 a b +
  int8_dot_range_Z sa sb (k0 + Z.of_nat k1) k2 a b.
Proof.
  intros sa sb k0 k1 k2 a b; induction k2 as [| k2 IH].
  - rewrite Nat.add_0_r; simpl; lia.
  - rewrite Nat.add_succ_r; simpl.
    rewrite IH.
    replace (k0 + Z.of_nat (k1 + k2)) with (k0 + Z.of_nat k1 + Z.of_nat k2) by lia.
    lia.
Qed.

Lemma int8_dot_range_ext : forall sa sb k0 k a1 a2 b1 b2,
  (forall j, 0 <= j < Z.of_nat k -> a1 (k0 + j) = a2 (k0 + j) /\ b1 (k0 + j) = b2 (k0 + j)) ->
  int8_dot_range_Z sa sb k0 k a1 b1 = int8_dot_range_Z sa sb k0 k a2 b2.
Proof.
  intros sa sb k0 k a1 a2 b1 b2 Hext; induction k as [| k IH]; [reflexivity |].
  simpl; rewrite IH.
  - destruct (Hext (Z.of_nat k) ltac:(lia)) as [Ha Hb]; rewrite Ha, Hb; reflexivity.
  - intros j Hj; apply Hext; lia.
Qed.

Lemma int8_dot_range_abs_bound : forall sa sb k0 k a b,
  Z.abs (int8_dot_range_Z sa sb k0 k a b) <= Z.of_nat k * int8_max_prod sa sb.
Proof.
  intros sa sb k0 k a b; induction k as [| k IH].
  - simpl; lia.
  - simpl int8_dot_range_Z.
    pose proof (Z.abs_triangle (int8_dot_range_Z sa sb k0 k a b)
                  (decode_int8 sa (a (k0 + Z.of_nat k)) * decode_int8 sb (b (k0 + Z.of_nat k)))).
    pose proof (int8_prod_abs_bound sa sb (a (k0 + Z.of_nat k)) (b (k0 + Z.of_nat k))).
    replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
    lia.
Qed.

Theorem int8_dot_abs_bound : forall sa sb k a b,
  Z.abs (int8_dot_Z sa sb k a b) <= Z.of_nat k * int8_max_prod sa sb.
Proof.
  intros sa sb k a b; unfold int8_dot_Z; apply int8_dot_range_abs_bound.
Qed.

Lemma int8_dot_range_const : forall sa sb k0 k va vb,
  int8_dot_range_Z sa sb k0 k (fun _ => va) (fun _ => vb) =
  Z.of_nat k * (decode_int8 sa va * decode_int8 sb vb).
Proof.
  intros sa sb k0 k va vb; induction k as [| k IH]; [simpl; lia |].
  simpl int8_dot_range_Z; rewrite IH; lia.
Qed.

Theorem int8_dot_no_overflow : forall sa sb acc0 k a b,
  Z.abs acc0 + Z.of_nat k * int8_max_prod sa sb <= s32_max ->
  in_s32_range (acc0 + int8_dot_Z sa sb k a b) /\
  wrap_s32 (acc0 + int8_dot_Z sa sb k a b) = acc0 + int8_dot_Z sa sb k a b.
Proof.
  intros sa sb acc0 k a b Hbound.
  pose proof (int8_dot_abs_bound sa sb k a b) as Hdot.
  assert (Hin : in_s32_range (acc0 + int8_dot_Z sa sb k a b)).
  { unfold in_s32_range, s32_min, s32_max in *.
    change (2 ^ 31) with 2147483648 in *. lia. }
  split; [exact Hin | apply wrap_s32_id; exact Hin].
Qed.

(** ** 3. Ampere A100 [mma.sync.aligned.m16n8k32] lane bijectivity & exact dot *)

Theorem mma_int8_a_lane_bijective :
  (forall lane reg byte,
     0 <= lane < 32 -> 0 <= reg < 4 -> 0 <= byte < 4 ->
     let '(row, k) := mma_int8_a_lane lane reg byte in
     0 <= row < 16 /\ 0 <= k < 32 /\ mma_int8_a_inv row k = (lane, reg, byte)) /\
  (forall row k,
     0 <= row < 16 -> 0 <= k < 32 ->
     let '(lane, reg, byte) := mma_int8_a_inv row k in
     0 <= lane < 32 /\ 0 <= reg < 4 /\ 0 <= byte < 4 /\ mma_int8_a_lane lane reg byte = (row, k)).
Proof.
  split.
  - intros lane reg byte Hlane Hreg Hbyte.
    unfold mma_int8_a_lane, mma_int8_a_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    pose proof (Z.div_mod reg 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound reg 2 ltac:(lia)).
    assert (Hrow : 0 <= lane / 4 + 8 * (reg mod 2) < 16) by lia.
    assert (Hk : 0 <= 16 * (reg / 2) + 4 * (lane mod 4) + byte < 32) by lia.
    split; [exact Hrow | split; [exact Hk |]].
    assert (Hrmod : (lane / 4 + 8 * (reg mod 2)) mod 8 = lane / 4).
    { replace (lane / 4 + 8 * (reg mod 2)) with (lane / 4 + (reg mod 2) * 8) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrdiv : (lane / 4 + 8 * (reg mod 2)) / 8 = reg mod 2).
    { replace (lane / 4 + 8 * (reg mod 2)) with (lane / 4 + (reg mod 2) * 8) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hkmod16 : (16 * (reg / 2) + 4 * (lane mod 4) + byte) mod 16 = 4 * (lane mod 4) + byte).
    { replace (16 * (reg / 2) + 4 * (lane mod 4) + byte)
        with ((4 * (lane mod 4) + byte) + (reg / 2) * 16) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hkdiv16 : (16 * (reg / 2) + 4 * (lane mod 4) + byte) / 16 = reg / 2).
    { replace (16 * (reg / 2) + 4 * (lane mod 4) + byte)
        with ((4 * (lane mod 4) + byte) + (reg / 2) * 16) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hk4div : (4 * (lane mod 4) + byte) / 4 = lane mod 4).
    { replace (4 * (lane mod 4) + byte) with (byte + (lane mod 4) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hkmod4 : (16 * (reg / 2) + 4 * (lane mod 4) + byte) mod 4 = byte).
    { replace (16 * (reg / 2) + 4 * (lane mod 4) + byte)
        with (byte + (4 * (reg / 2) + (lane mod 4)) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hrmod, Hrdiv, Hkmod16, Hkdiv16, Hk4div, Hkmod4.
    repeat f_equal; lia.
  - intros row k Hrow Hk.
    unfold mma_int8_a_inv, mma_int8_a_lane.
    pose proof (Z.div_mod row 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound row 8 ltac:(lia)).
    pose proof (Z.div_mod k 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound k 16 ltac:(lia)).
    pose proof (Z.div_mod (k mod 16) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (k mod 16) 4 ltac:(lia)).
    assert (Hkmod4eq : (k mod 16) mod 4 = k mod 4).
    { replace k with (k mod 16 + (k / 16) * 16) at 2 by lia.
      replace (k mod 16 + (k / 16) * 16) with (k mod 16 + (4 * (k / 16)) * 4) by ring.
      rewrite Z.mod_add by lia; reflexivity. }
    assert (Hl : 0 <= 4 * (row mod 8) + (k mod 16) / 4 < 32) by lia.
    assert (Hr : 0 <= row / 8 + 2 * (k / 16) < 4) by lia.
    assert (Hb : 0 <= k mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    repeat split; try lia.
    assert (Hldiv : (4 * (row mod 8) + (k mod 16) / 4) / 4 = row mod 8).
    { replace (4 * (row mod 8) + (k mod 16) / 4) with ((k mod 16) / 4 + (row mod 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hlmod : (4 * (row mod 8) + (k mod 16) / 4) mod 4 = (k mod 16) / 4).
    { replace (4 * (row mod 8) + (k mod 16) / 4) with ((k mod 16) / 4 + (row mod 8) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrmod : (row / 8 + 2 * (k / 16)) mod 2 = row / 8).
    { replace (row / 8 + 2 * (k / 16)) with (row / 8 + (k / 16) * 2) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrdiv : (row / 8 + 2 * (k / 16)) / 2 = k / 16).
    { replace (row / 8 + 2 * (k / 16)) with (row / 8 + (k / 16) * 2) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    rewrite Hldiv, Hlmod, Hrmod, Hrdiv; f_equal; lia.
Qed.

Theorem mma_int8_b_lane_bijective :
  (forall lane reg byte,
     0 <= lane < 32 -> 0 <= reg < 2 -> 0 <= byte < 4 ->
     let '(k, col) := mma_int8_b_lane lane reg byte in
     0 <= k < 32 /\ 0 <= col < 8 /\ mma_int8_b_inv k col = (lane, reg, byte)) /\
  (forall k col,
     0 <= k < 32 -> 0 <= col < 8 ->
     let '(lane, reg, byte) := mma_int8_b_inv k col in
     0 <= lane < 32 /\ 0 <= reg < 2 /\ 0 <= byte < 4 /\ mma_int8_b_lane lane reg byte = (k, col)).
Proof.
  split.
  - intros lane reg byte Hlane Hreg Hbyte.
    unfold mma_int8_b_lane, mma_int8_b_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    assert (Hk : 0 <= 16 * reg + 4 * (lane mod 4) + byte < 32) by lia.
    assert (Hcol : 0 <= lane / 4 < 8) by lia.
    split; [exact Hk | split; [exact Hcol |]].
    assert (Hkmod16 : (16 * reg + 4 * (lane mod 4) + byte) mod 16 = 4 * (lane mod 4) + byte).
    { replace (16 * reg + 4 * (lane mod 4) + byte)
        with ((4 * (lane mod 4) + byte) + reg * 16) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hkdiv16 : (16 * reg + 4 * (lane mod 4) + byte) / 16 = reg).
    { replace (16 * reg + 4 * (lane mod 4) + byte)
        with ((4 * (lane mod 4) + byte) + reg * 16) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hk4div : (4 * (lane mod 4) + byte) / 4 = lane mod 4).
    { replace (4 * (lane mod 4) + byte) with (byte + (lane mod 4) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hkmod4 : (16 * reg + 4 * (lane mod 4) + byte) mod 4 = byte).
    { replace (16 * reg + 4 * (lane mod 4) + byte)
        with (byte + (4 * reg + lane mod 4) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hkmod16, Hkdiv16, Hk4div, Hkmod4.
    repeat f_equal; lia.
  - intros k col Hk Hcol.
    unfold mma_int8_b_inv, mma_int8_b_lane.
    pose proof (Z.div_mod k 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound k 16 ltac:(lia)).
    pose proof (Z.div_mod (k mod 16) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (k mod 16) 4 ltac:(lia)).
    assert (Hkmod4eq : (k mod 16) mod 4 = k mod 4).
    { replace k with (k mod 16 + (k / 16) * 16) at 2 by lia.
      replace (k mod 16 + (k / 16) * 16) with (k mod 16 + (4 * (k / 16)) * 4) by ring.
      rewrite Z.mod_add by lia; reflexivity. }
    assert (Hl : 0 <= 4 * col + (k mod 16) / 4 < 32) by lia.
    assert (Hr : 0 <= k / 16 < 2) by lia.
    assert (Hb : 0 <= k mod 4 < 4) by (apply Z.mod_pos_bound; lia).
    repeat split; try lia.
    assert (Hldiv : (4 * col + (k mod 16) / 4) / 4 = col).
    { replace (4 * col + (k mod 16) / 4) with ((k mod 16) / 4 + col * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hlmod : (4 * col + (k mod 16) / 4) mod 4 = (k mod 16) / 4).
    { replace (4 * col + (k mod 16) / 4) with ((k mod 16) / 4 + col * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hldiv, Hlmod; f_equal; lia.
Qed.

Definition mma_int8_d_inv (row col : Z) : Z * Z :=
  (4 * (row mod 8) + col / 2, 2 * (row / 8) + col mod 2).

Theorem mma_int8_d_lane_bijective :
  (forall lane reg,
     0 <= lane < 32 -> 0 <= reg < 4 ->
     let '(row, col) := mma_int8_d_lane lane reg in
     0 <= row < 16 /\ 0 <= col < 8 /\ mma_int8_d_inv row col = (lane, reg)) /\
  (forall row col,
     0 <= row < 16 -> 0 <= col < 8 ->
     let '(lane, reg) := mma_int8_d_inv row col in
     0 <= lane < 32 /\ 0 <= reg < 4 /\ mma_int8_d_lane lane reg = (row, col)).
Proof.
  split.
  - intros lane reg Hlane Hreg.
    unfold mma_int8_d_lane, mma_int8_d_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    pose proof (Z.div_mod reg 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound reg 2 ltac:(lia)).
    assert (Hrow : 0 <= lane / 4 + 8 * (reg / 2) < 16) by lia.
    assert (Hcol : 0 <= 2 * (lane mod 4) + reg mod 2 < 8) by lia.
    split; [exact Hrow | split; [exact Hcol |]].
    assert (Hrmod : (lane / 4 + 8 * (reg / 2)) mod 8 = lane / 4).
    { replace (lane / 4 + 8 * (reg / 2)) with (lane / 4 + (reg / 2) * 8) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrdiv : (lane / 4 + 8 * (reg / 2)) / 8 = reg / 2).
    { replace (lane / 4 + 8 * (reg / 2)) with (lane / 4 + (reg / 2) * 8) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcdiv : (2 * (lane mod 4) + reg mod 2) / 2 = lane mod 4).
    { replace (2 * (lane mod 4) + reg mod 2) with (reg mod 2 + (lane mod 4) * 2) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcmod : (2 * (lane mod 4) + reg mod 2) mod 2 = reg mod 2).
    { replace (2 * (lane mod 4) + reg mod 2) with (reg mod 2 + (lane mod 4) * 2) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hrmod, Hrdiv, Hcdiv, Hcmod; f_equal; lia.
  - intros row col Hrow Hcol.
    unfold mma_int8_d_inv, mma_int8_d_lane.
    pose proof (Z.div_mod row 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound row 8 ltac:(lia)).
    pose proof (Z.div_mod col 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound col 2 ltac:(lia)).
    assert (Hl : 0 <= 4 * (row mod 8) + col / 2 < 32) by lia.
    assert (Hr : 0 <= 2 * (row / 8) + col mod 2 < 4) by lia.
    repeat split; try lia.
    assert (Hldiv : (4 * (row mod 8) + col / 2) / 4 = row mod 8).
    { replace (4 * (row mod 8) + col / 2) with (col / 2 + (row mod 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hlmod : (4 * (row mod 8) + col / 2) mod 4 = col / 2).
    { replace (4 * (row mod 8) + col / 2) with (col / 2 + (row mod 8) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrdiv : (2 * (row / 8) + col mod 2) / 2 = row / 8).
    { replace (2 * (row / 8) + col mod 2) with (col mod 2 + (row / 8) * 2) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod : (2 * (row / 8) + col mod 2) mod 2 = col mod 2).
    { replace (2 * (row / 8) + col mod 2) with (col mod 2 + (row / 8) * 2) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hldiv, Hlmod, Hrdiv, Hrmod; f_equal; lia.
Qed.

Lemma mma_int8_frag_read_a_load : forall sa A row k,
  0 <= row < 16 -> 0 <= k < 32 ->
  mma_int8_frag_read_a sa (mma_int8_load_a_frag A) row k = decode_int8 sa (A row k).
Proof.
  intros sa A row k Hrow Hk.
  unfold mma_int8_frag_read_a.
  pose proof (proj2 mma_int8_a_lane_bijective row k Hrow Hk) as Hbij.
  destruct (mma_int8_a_inv row k) as [[lane reg] byte] eqn:Einv.
  destruct Hbij as [Hl [Hr [Hb Hback]]].
  unfold mma_int8_load_a_frag.
  destruct (mma_int8_a_lane lane reg 0) as [r0 k0] eqn:E0.
  destruct (mma_int8_a_lane lane reg 1) as [r1 k1] eqn:E1.
  destruct (mma_int8_a_lane lane reg 2) as [r2 k2] eqn:E2.
  destruct (mma_int8_a_lane lane reg 3) as [r3 k3] eqn:E3.
  rewrite decode_u32_lane_pack by exact Hb.
  assert (Hcases : byte = 0 \/ byte = 1 \/ byte = 2 \/ byte = 3) by lia.
  destruct Hcases as [-> | [-> | [-> | ->]]]; simpl;
    [rewrite E0 in Hback | rewrite E1 in Hback | rewrite E2 in Hback | rewrite E3 in Hback];
    inversion Hback; reflexivity.
Qed.

Lemma mma_int8_frag_read_b_load : forall sb B k col,
  0 <= k < 32 -> 0 <= col < 8 ->
  mma_int8_frag_read_b sb (mma_int8_load_b_frag B) k col = decode_int8 sb (B k col).
Proof.
  intros sb B k col Hk Hcol.
  unfold mma_int8_frag_read_b.
  pose proof (proj2 mma_int8_b_lane_bijective k col Hk Hcol) as Hbij.
  destruct (mma_int8_b_inv k col) as [[lane reg] byte] eqn:Einv.
  destruct Hbij as [Hl [Hr [Hb Hback]]].
  unfold mma_int8_load_b_frag.
  destruct (mma_int8_b_lane lane reg 0) as [k0 c0] eqn:E0.
  destruct (mma_int8_b_lane lane reg 1) as [k1 c1] eqn:E1.
  destruct (mma_int8_b_lane lane reg 2) as [k2 c2] eqn:E2.
  destruct (mma_int8_b_lane lane reg 3) as [k3 c3] eqn:E3.
  rewrite decode_u32_lane_pack by exact Hb.
  assert (Hcases : byte = 0 \/ byte = 1 \/ byte = 2 \/ byte = 3) by lia.
  destruct Hcases as [-> | [-> | [-> | ->]]]; simpl;
    [rewrite E0 in Hback | rewrite E1 in Hback | rewrite E2 in Hback | rewrite E3 in Hback];
    inversion Hback; reflexivity.
Qed.

Lemma mma_int8_frag_dot_load_eq : forall sa sb A B row col k,
  0 <= row < 16 -> 0 <= col < 8 -> (k <= 32)%nat ->
  mma_int8_frag_dot_Z sa sb (mma_int8_load_a_frag A) (mma_int8_load_b_frag B) row col k =
  int8_dot_Z sa sb k (A row) (fun j => B j col).
Proof.
  intros sa sb A B row col k Hrow Hcol Hk; induction k as [| k IH]; [reflexivity |].
  simpl; rewrite IH by lia.
  rewrite mma_int8_frag_read_a_load by lia.
  rewrite mma_int8_frag_read_b_load by lia.
  unfold int8_dot_Z; simpl; reflexivity.
Qed.

(** Exact 32-term Z dot-product equivalence for A100 [mma.sync.m16n8k32]. *)
Theorem mma_int8_exact_dot : forall sa sb A B C lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int8_d_lane lane reg in
  mma_int8_step_Z sa sb (mma_int8_load_a_frag A) (mma_int8_load_b_frag B)
    (mma_int8_load_c_frag C) lane reg =
  C row col + int8_dot_Z sa sb 32%nat (A row) (fun j => B j col).
Proof.
  intros sa sb A B C lane reg Hlane Hreg.
  pose proof (proj1 mma_int8_d_lane_bijective lane reg Hlane Hreg) as Hbij.
  unfold mma_int8_step_Z, mma_int8_load_c_frag.
  destruct (mma_int8_d_lane lane reg) as [row col] eqn:Ed.
  destruct Hbij as [Hrow [Hcol _]].
  rewrite mma_int8_frag_dot_load_eq by lia; reflexivity.
Qed.

Theorem mma_int8_step_s32_eq : forall sa sb A B C lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int8_d_lane lane reg in
  mma_int8_step_s32 sa sb (mma_int8_load_a_frag A) (mma_int8_load_b_frag B)
    (mma_int8_load_c_frag C) lane reg =
  wrap_s32 (C row col + int8_dot_Z sa sb 32%nat (A row) (fun j => B j col)).
Proof.
  intros sa sb A B C lane reg Hlane Hreg.
  unfold mma_int8_step_s32.
  pose proof (mma_int8_exact_dot sa sb A B C lane reg Hlane Hreg) as Hdot.
  destruct (mma_int8_d_lane lane reg) as [row col]; rewrite Hdot; reflexivity.
Qed.

(** ** 4. Hopper H100/GH200 [wgmma.m64nNk32] shape reflection, bijectivity, & exact dot *)

Lemma wgmma_int8_n_validb_spec : forall N,
  wgmma_int8_n_validb N = true <-> wgmma_int8_n_valid N.
Proof.
  intro N; unfold wgmma_int8_n_validb, wgmma_int8_n_valid.
  rewrite Bool.orb_true_iff, !Bool.andb_true_iff, !Z.leb_le, Z.ltb_lt, !Z.eqb_eq; lia.
Qed.

Lemma wgmma_int8_n_valid_mod8 : forall N,
  wgmma_int8_n_valid N -> 8 <= N <= 256 /\ N mod 8 = 0.
Proof.
  intros N [[Hr Hm] | [Hr Hm]]; [split; lia | split; [lia|]].
  pose proof (Z.div_mod N 16 ltac:(lia)) as Hdm.
  replace N with (0 + (2 * (N / 16)) * 8) by lia.
  rewrite Z.mod_add by lia; reflexivity.
Qed.

Lemma wgmma_int8_n_40_rejected : wgmma_int8_n_validb 40 = false.
Proof. reflexivity. Qed.

Definition wgmma_int8_d_inv (row col : Z) : Z * Z :=
  (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2,
   4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2).

Theorem wgmma_int8_d_lane_bijective : forall N,
  wgmma_int8_n_valid N ->
  (forall tid reg,
     0 <= tid < 128 -> 0 <= reg < N / 2 ->
     let '(row, col) := wgmma_int8_d_lane tid reg in
     0 <= row < 64 /\ 0 <= col < N /\ wgmma_int8_d_inv row col = (tid, reg)) /\
  (forall row col,
     0 <= row < 64 -> 0 <= col < N ->
     let '(tid, reg) := wgmma_int8_d_inv row col in
     0 <= tid < 128 /\ 0 <= reg < N / 2 /\ wgmma_int8_d_lane tid reg = (row, col)).
Proof.
  intros N HN.
  destruct (wgmma_int8_n_valid_mod8 N HN) as [HNrange HNmod].
  pose proof (Z.div_mod N 8 ltac:(lia)) as HN8.
  assert (HN_eq : N = 8 * (N / 8)) by lia.
  assert (HN2_eq : N / 2 = 4 * (N / 8)).
  { rewrite HN_eq at 1; replace (8 * (N / 8)) with ((4 * (N / 8)) * 2) by ring.
    rewrite Z.div_mul by lia; reflexivity. }
  split.
  - intros tid reg Htid Hreg.
    unfold wgmma_int8_d_lane, wgmma_int8_d_inv.
    pose proof (Z.div_mod tid 32 ltac:(lia)).
    pose proof (Z.mod_pos_bound tid 32 ltac:(lia)).
    pose proof (Z.div_mod (tid mod 32) 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound (tid mod 32) 4 ltac:(lia)).
    assert (Htidmod4 : (tid mod 32) mod 4 = tid mod 4).
    { replace tid with (tid mod 32 + (tid / 32) * 32) at 2 by lia.
      replace (tid mod 32 + (tid / 32) * 32) with (tid mod 32 + (8 * (tid / 32)) * 4) by ring.
      rewrite Z.mod_add by lia; reflexivity. }
    pose proof (Z.div_mod reg 4 ltac:(lia)).
    pose proof (Z.mod_pos_bound reg 4 ltac:(lia)).
    pose proof (Z.div_mod (reg mod 4) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (reg mod 4) 2 ltac:(lia)).
    assert (Hregmod2 : (reg mod 4) mod 2 = reg mod 2).
    { replace reg with (reg mod 4 + (reg / 4) * 4) at 2 by lia.
      replace (reg mod 4 + (reg / 4) * 4) with (reg mod 4 + (2 * (reg / 4)) * 2) by ring.
      rewrite Z.mod_add by lia; reflexivity. }
    assert (Hrow : 0 <= 16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2) < 64) by lia.
    assert (Hcol : 0 <= 8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2 < N) by lia.
    split; [exact Hrow | split; [exact Hcol |]].
    assert (Hrdiv16 : (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) / 16 = tid / 32).
    { replace (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2))
        with (((tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) + (tid / 32) * 16) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod16 : (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) mod 16 =
                      (tid mod 32) / 4 + 8 * ((reg mod 4) / 2)).
    { replace (16 * (tid / 32) + (tid mod 32) / 4 + 8 * ((reg mod 4) / 2))
        with (((tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) + (tid / 32) * 16) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hr8mod : ((tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) mod 8 = (tid mod 32) / 4).
    { replace ((tid mod 32) / 4 + 8 * ((reg mod 4) / 2))
        with ((tid mod 32) / 4 + ((reg mod 4) / 2) * 8) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hr8div : ((tid mod 32) / 4 + 8 * ((reg mod 4) / 2)) / 8 = (reg mod 4) / 2).
    { replace ((tid mod 32) / 4 + 8 * ((reg mod 4) / 2))
        with ((tid mod 32) / 4 + ((reg mod 4) / 2) * 8) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcdiv8 : (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2) / 8 = reg / 4).
    { replace (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2)
        with ((2 * (tid mod 4) + reg mod 2) + (reg / 4) * 8) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcmod8 : (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2) mod 8 = 2 * (tid mod 4) + reg mod 2).
    { replace (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2)
        with ((2 * (tid mod 4) + reg mod 2) + (reg / 4) * 8) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hc2div : (2 * (tid mod 4) + reg mod 2) / 2 = tid mod 4).
    { replace (2 * (tid mod 4) + reg mod 2) with (reg mod 2 + (tid mod 4) * 2) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hcmod2 : (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2) mod 2 = reg mod 2).
    { replace (8 * (reg / 4) + 2 * (tid mod 4) + reg mod 2)
        with (reg mod 2 + (4 * (reg / 4) + tid mod 4) * 2) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Hrdiv16, Hrmod16, Hr8mod, Hr8div, Hcdiv8, Hcmod8, Hc2div, Hcmod2.
    f_equal; lia.
  - intros row col Hrow Hcol.
    unfold wgmma_int8_d_inv, wgmma_int8_d_lane.
    pose proof (Z.div_mod row 16 ltac:(lia)).
    pose proof (Z.mod_pos_bound row 16 ltac:(lia)).
    pose proof (Z.div_mod (row mod 16) 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound (row mod 16) 8 ltac:(lia)).
    pose proof (Z.div_mod col 8 ltac:(lia)).
    pose proof (Z.mod_pos_bound col 8 ltac:(lia)).
    pose proof (Z.div_mod (col mod 8) 2 ltac:(lia)).
    pose proof (Z.mod_pos_bound (col mod 8) 2 ltac:(lia)).
    assert (Hcolmod2 : (col mod 8) mod 2 = col mod 2).
    { replace col with (col mod 8 + (col / 8) * 8) at 2 by lia.
      replace (col mod 8 + (col / 8) * 8) with (col mod 8 + (4 * (col / 8)) * 2) by ring.
      rewrite Z.mod_add by lia; reflexivity. }
    assert (Htid : 0 <= 32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2 < 128) by lia.
    assert (Hreg : 0 <= 4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2 < N / 2) by lia.
    repeat split; try lia.
    assert (Htdiv32 : (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2) / 32 = row / 16).
    { replace (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2)
        with ((4 * ((row mod 16) mod 8) + (col mod 8) / 2) + (row / 16) * 32) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Htmod32 : (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2) mod 32 =
                      4 * ((row mod 16) mod 8) + (col mod 8) / 2).
    { replace (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2)
        with ((4 * ((row mod 16) mod 8) + (col mod 8) / 2) + (row / 16) * 32) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Ht4div : (4 * ((row mod 16) mod 8) + (col mod 8) / 2) / 4 = (row mod 16) mod 8).
    { replace (4 * ((row mod 16) mod 8) + (col mod 8) / 2)
        with ((col mod 8) / 2 + ((row mod 16) mod 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Htmod4 : (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2) mod 4 = (col mod 8) / 2).
    { replace (32 * (row / 16) + 4 * ((row mod 16) mod 8) + (col mod 8) / 2)
        with ((col mod 8) / 2 + (8 * (row / 16) + (row mod 16) mod 8) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hrdiv4 : (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2) / 4 = col / 8).
    { replace (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2)
        with ((2 * ((row mod 16) / 8) + col mod 2) + (col / 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod4 : (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2) mod 4 =
                     2 * ((row mod 16) / 8) + col mod 2).
    { replace (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2)
        with ((2 * ((row mod 16) / 8) + col mod 2) + (col / 8) * 4) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    assert (Hr2div : (2 * ((row mod 16) / 8) + col mod 2) / 2 = (row mod 16) / 8).
    { replace (2 * ((row mod 16) / 8) + col mod 2)
        with (col mod 2 + ((row mod 16) / 8) * 2) by ring.
      rewrite Z.div_add by lia; rewrite Z.div_small by lia; lia. }
    assert (Hrmod2 : (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2) mod 2 = col mod 2).
    { replace (4 * (col / 8) + 2 * ((row mod 16) / 8) + col mod 2)
        with (col mod 2 + (2 * (col / 8) + (row mod 16) / 8) * 2) by ring.
      rewrite Z.mod_add by lia; apply Z.mod_small; lia. }
    rewrite Htdiv32, Htmod32, Ht4div, Htmod4, Hrdiv4, Hrmod4, Hr2div, Hrmod2.
    f_equal; lia.
Qed.

Theorem wgmma_int8_exact_dot : forall N sa sb A B C tid reg,
  wgmma_int8_n_valid N -> 0 <= tid < 128 -> 0 <= reg < N / 2 ->
  let '(row, col) := wgmma_int8_d_lane tid reg in
  0 <= row < 64 /\ 0 <= col < N /\
  wgmma_int8_step_Z sa sb A B (wgmma_int8_load_c_frag C) tid reg =
  C row col + int8_dot_Z sa sb 32%nat (A row) (fun j => B j col).
Proof.
  intros N sa sb A B C tid reg HN Htid Hreg.
  pose proof (proj1 (wgmma_int8_d_lane_bijective N HN) tid reg Htid Hreg) as Hbij.
  unfold wgmma_int8_step_Z, wgmma_int8_load_c_frag.
  destruct (wgmma_int8_d_lane tid reg) as [row col].
  destruct Hbij as [Hrow [Hcol _]]; repeat split; lia || reflexivity.
Qed.

(** ** 5. Chained K-tile overflow-freedom proofs *)

Lemma int8_dot_range_slice_tile : forall sa sb A B row col t m,
  int8_dot_range_Z sa sb 0 m (slice_a_tile A t row) (fun j => slice_b_tile B t j col) =
  int8_dot_range_Z sa sb (0 + Z.of_nat (32 * t)) m (A row) (fun j => B j col).
Proof.
  intros sa sb A B row col t m; induction m as [| m IHm]; [reflexivity |].
  cbn [int8_dot_range_Z]; rewrite IHm; unfold slice_a_tile, slice_b_tile.
  replace (32 * Z.of_nat t + (0 + Z.of_nat m))
    with (0 + Z.of_nat (32 * t) + Z.of_nat m) by lia; reflexivity.
Qed.

Lemma mma_int8_chain_s32_wrapped_exact : forall sa sb A B C k_tiles lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int8_d_lane lane reg in
  mma_int8_chain_s32 sa sb A B C k_tiles lane reg =
  wrap_s32 (C row col + int8_dot_Z sa sb (32 * k_tiles)%nat (A row) (fun j => B j col)).
Proof.
  intros sa sb A B C k_tiles lane reg Hlane Hreg.
  pose proof (proj1 mma_int8_d_lane_bijective lane reg Hlane Hreg) as Hbij.
  destruct (mma_int8_d_lane lane reg) as [row col] eqn:Ed.
  destruct Hbij as [Hrow [Hcol _]].
  induction k_tiles as [| t IH].
  - simpl; unfold mma_int8_load_c_frag; rewrite Ed; simpl; rewrite Z.add_0_r; reflexivity.
  - simpl mma_int8_chain_s32.
    unfold mma_int8_step_s32, mma_int8_step_Z; rewrite Ed.
    rewrite IH.
    rewrite mma_int8_frag_dot_load_eq by lia.
    rewrite wrap_s32_add_l.
    replace (32 * S t)%nat with (32 * t + 32)%nat by lia.
    unfold int8_dot_Z; rewrite int8_dot_range_split.
    rewrite int8_dot_range_slice_tile; rewrite Z.add_assoc; reflexivity.
Qed.

(** Every intermediate step and final output of a K-chained A100 [mma.sync.m16n8k32]
    stays strictly inside [in_s32_range] and equals the exact mathematical Z dot product. *)
Theorem int8_mma_chain_no_overflow : forall sa sb A B C k_tiles lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int8_d_lane lane reg in
  Z.abs (C row col) + Z.of_nat (32 * k_tiles) * int8_max_prod sa sb <= s32_max ->
  (forall t, (t <= k_tiles)%nat ->
     in_s32_range (C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
     mma_int8_chain_s32 sa sb A B C t lane reg =
     C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
  mma_int8_chain_s32 sa sb A B C k_tiles lane reg =
  C row col + int8_dot_Z sa sb (32 * k_tiles)%nat (A row) (fun j => B j col).
Proof.
  intros sa sb A B C k_tiles lane reg Hlane Hreg.
  destruct (mma_int8_d_lane lane reg) as [row col] eqn:Ed.
  intro Hbound.
  assert (Hall : forall t, (t <= k_tiles)%nat ->
    in_s32_range (C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
    mma_int8_chain_s32 sa sb A B C t lane reg =
    C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)).
  { intros t Ht.
    pose proof (mma_int8_chain_s32_wrapped_exact sa sb A B C t lane reg Hlane Hreg) as Hw.
    rewrite Ed in Hw; rewrite Hw.
    assert (Htbound : Z.abs (C row col) + Z.of_nat (32 * t) * int8_max_prod sa sb <= s32_max).
    { assert (0 <= int8_max_prod sa sb) by (destruct sa, sb; unfold int8_max_prod, int8_max_abs; lia).
      assert (Z.of_nat (32 * t) <= Z.of_nat (32 * k_tiles)) by lia.
      nia. }
    apply int8_dot_no_overflow; exact Htbound. }
  split; [exact Hall | apply (proj2 (Hall k_tiles (Nat.le_refl k_tiles)))].
Qed.

Lemma wgmma_int8_chain_s32_wrapped_exact : forall N sa sb A B C k_tiles tid reg,
  wgmma_int8_n_valid N -> 0 <= tid < 128 -> 0 <= reg < N / 2 ->
  let '(row, col) := wgmma_int8_d_lane tid reg in
  wgmma_int8_chain_s32 sa sb A B C k_tiles tid reg =
  wrap_s32 (C row col + int8_dot_Z sa sb (32 * k_tiles)%nat (A row) (fun j => B j col)).
Proof.
  intros N sa sb A B C k_tiles tid reg HN Htid Hreg.
  destruct (wgmma_int8_d_lane tid reg) as [row col] eqn:Ed.
  induction k_tiles as [| t IH].
  - simpl; unfold wgmma_int8_load_c_frag; rewrite Ed; simpl; rewrite Z.add_0_r; reflexivity.
  - simpl wgmma_int8_chain_s32.
    unfold wgmma_int8_step_s32, wgmma_int8_step_Z; rewrite Ed.
    rewrite IH, wrap_s32_add_l.
    replace (32 * S t)%nat with (32 * t + 32)%nat by lia.
    unfold int8_dot_Z; rewrite int8_dot_range_split.
    rewrite int8_dot_range_slice_tile; rewrite Z.add_assoc; reflexivity.
Qed.

Theorem int8_wgmma_chain_no_overflow : forall N sa sb A B C k_tiles tid reg,
  wgmma_int8_n_valid N -> 0 <= tid < 128 -> 0 <= reg < N / 2 ->
  let '(row, col) := wgmma_int8_d_lane tid reg in
  Z.abs (C row col) + Z.of_nat (32 * k_tiles) * int8_max_prod sa sb <= s32_max ->
  0 <= row < 64 /\ 0 <= col < N /\
  (forall t, (t <= k_tiles)%nat ->
     in_s32_range (C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
     wgmma_int8_chain_s32 sa sb A B C t tid reg =
     C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
  wgmma_int8_chain_s32 sa sb A B C k_tiles tid reg =
  C row col + int8_dot_Z sa sb (32 * k_tiles)%nat (A row) (fun j => B j col).
Proof.
  intros N sa sb A B C k_tiles tid reg HN Htid Hreg.
  pose proof (proj1 (wgmma_int8_d_lane_bijective N HN) tid reg Htid Hreg) as Hbij.
  destruct (wgmma_int8_d_lane tid reg) as [row col] eqn:Ed.
  destruct Hbij as [Hrow [Hcol _]].
  intro Hbound.
  assert (Hall : forall t, (t <= k_tiles)%nat ->
    in_s32_range (C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)) /\
    wgmma_int8_chain_s32 sa sb A B C t tid reg =
    C row col + int8_dot_Z sa sb (32 * t)%nat (A row) (fun j => B j col)).
  { intros t Ht.
    pose proof (wgmma_int8_chain_s32_wrapped_exact N sa sb A B C t tid reg HN Htid Hreg) as Hw.
    rewrite Ed in Hw; rewrite Hw.
    assert (Htbound : Z.abs (C row col) + Z.of_nat (32 * t) * int8_max_prod sa sb <= s32_max).
    { assert (0 <= int8_max_prod sa sb) by (destruct sa, sb; unfold int8_max_prod, int8_max_abs; lia).
      assert (Z.of_nat (32 * t) <= Z.of_nat (32 * k_tiles)) by lia.
      nia. }
    apply int8_dot_no_overflow; exact Htbound. }
  split; [exact Hrow | split; [exact Hcol | split; [exact Hall | apply (proj2 (Hall k_tiles (Nat.le_refl k_tiles)))]]].
Qed.

(** ** 6. Tight per-sign-pair safe K-depth thresholds and overflow witnesses *)

Theorem int8_safe_k_s8_s8 : forall k a b,
  Z.of_nat k <= 131071 ->
  in_s32_range (int8_dot_Z Int8Signed Int8Signed k a b) /\
  wrap_s32 (int8_dot_Z Int8Signed Int8Signed k a b) =
  int8_dot_Z Int8Signed Int8Signed k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Signed Int8Signed 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

Theorem int8_safe_k_s8_u8 : forall k a b,
  Z.of_nat k <= 65792 ->
  in_s32_range (int8_dot_Z Int8Signed Int8Unsigned k a b) /\
  wrap_s32 (int8_dot_Z Int8Signed Int8Unsigned k a b) =
  int8_dot_Z Int8Signed Int8Unsigned k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Signed Int8Unsigned 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

(** Note: 65792 = 2056 * 32 is the tightest multiple-of-32 safe K-depth for s8*u8;
    65793 is the exact arbitrary-K threshold (65793 * 32640 = 2147483520 <= 2^31 - 1). *)
Theorem int8_safe_k_s8_u8_exact : forall k a b,
  Z.of_nat k <= 65793 ->
  in_s32_range (int8_dot_Z Int8Signed Int8Unsigned k a b) /\
  wrap_s32 (int8_dot_Z Int8Signed Int8Unsigned k a b) =
  int8_dot_Z Int8Signed Int8Unsigned k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Signed Int8Unsigned 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

Theorem int8_safe_k_u8_s8 : forall k a b,
  Z.of_nat k <= 65792 ->
  in_s32_range (int8_dot_Z Int8Unsigned Int8Signed k a b) /\
  wrap_s32 (int8_dot_Z Int8Unsigned Int8Signed k a b) =
  int8_dot_Z Int8Unsigned Int8Signed k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Unsigned Int8Signed 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

(** Symmetric exact arbitrary-K threshold for u8*s8:
    65793 * 32640 = 2147483520 <= 2^31 - 1. *)
Theorem int8_safe_k_u8_s8_exact : forall k a b,
  Z.of_nat k <= 65793 ->
  in_s32_range (int8_dot_Z Int8Unsigned Int8Signed k a b) /\
  wrap_s32 (int8_dot_Z Int8Unsigned Int8Signed k a b) =
  int8_dot_Z Int8Unsigned Int8Signed k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Unsigned Int8Signed 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

Theorem int8_safe_k_u8_u8 : forall k a b,
  Z.of_nat k <= 33025 ->
  in_s32_range (int8_dot_Z Int8Unsigned Int8Unsigned k a b) /\
  wrap_s32 (int8_dot_Z Int8Unsigned Int8Unsigned k a b) =
  int8_dot_Z Int8Unsigned Int8Unsigned k a b.
Proof.
  intros k a b Hk.
  pose proof (int8_dot_no_overflow Int8Unsigned Int8Unsigned 0 k a b) as Hno.
  rewrite Z.add_0_l in Hno; apply Hno.
  unfold int8_max_prod, int8_max_abs, s32_max; change (2 ^ 31) with 2147483648; lia.
Qed.

Theorem int8_safe_k_threshold_no_overflow : forall sa sb k a b,
  Z.of_nat k <= int8_safe_k_threshold sa sb ->
  in_s32_range (int8_dot_Z sa sb k a b) /\
  wrap_s32 (int8_dot_Z sa sb k a b) = int8_dot_Z sa sb k a b.
Proof.
  intros [] [] k a b Hk; simpl in Hk;
    [apply int8_safe_k_s8_s8
    |apply int8_safe_k_s8_u8
    |apply int8_safe_k_u8_s8
    |apply int8_safe_k_u8_u8]; exact Hk.
Qed.

(** Tightness witnesses: one step past each exact threshold genuinely overflows s32. *)
Theorem int8_overflow_witness_s8_s8 :
  let exact := int8_dot_Z Int8Signed Int8Signed (Z.to_nat 131072) (fun _ => 128) (fun _ => 128) in
  exact = 2147483648 /\ wrap_s32 exact = -2147483648 /\ wrap_s32 exact <> exact.
Proof.
  unfold int8_dot_Z; rewrite int8_dot_range_const, Z2Nat.id by lia.
  vm_compute; repeat split; discriminate || reflexivity.
Qed.

Theorem int8_overflow_witness_s8_u8 :
  let exact := int8_dot_Z Int8Signed Int8Unsigned (Z.to_nat 65794) (fun _ => 128) (fun _ => 255) in
  exact = -2147516160 /\ wrap_s32 exact = 2147451136 /\ wrap_s32 exact <> exact.
Proof.
  unfold int8_dot_Z; rewrite int8_dot_range_const, Z2Nat.id by lia.
  vm_compute; repeat split; discriminate || reflexivity.
Qed.

Theorem int8_overflow_witness_u8_s8 :
  let exact := int8_dot_Z Int8Unsigned Int8Signed (Z.to_nat 65794) (fun _ => 255) (fun _ => 128) in
  exact = -2147516160 /\ wrap_s32 exact = 2147451136 /\ wrap_s32 exact <> exact.
Proof.
  unfold int8_dot_Z; rewrite int8_dot_range_const, Z2Nat.id by lia.
  vm_compute; repeat split; discriminate || reflexivity.
Qed.

Theorem int8_overflow_witness_u8_u8 :
  let exact := int8_dot_Z Int8Unsigned Int8Unsigned (Z.to_nat 33026) (fun _ => 255) (fun _ => 255) in
  exact = 2147515650 /\ wrap_s32 exact = -2147451646 /\ wrap_s32 exact <> exact.
Proof.
  unfold int8_dot_Z; rewrite int8_dot_range_const, Z2Nat.id by lia.
  vm_compute; repeat split; discriminate || reflexivity.
Qed.
