(** * Derived Theory for 2:4 Structured Sparse & INT4 Tensor Cores (Ampere & Hopper)

    Proves over [Kcert.Spec.target.MmaSparseAndInt4] (all [Closed under the global context]):
    1. 2:4 Structured Sparsity ([mma.sp.sync.m16n8k32] / [wgmma.mma_async.sp.sync.aligned.m64nNk32]):
       - [decompress_2_4_exact]: exact reconstruction of any 2:4-sparse 4-element group;
       - [sparse_group_dot_eq_dense] and [sparse_groups_dot_eq_dense]: exact equivalence
         between compressed sparse dot products and full dense dot products over any
         semiring with zero;
       - [mma_sp_exact_dense_dot] (A100 [m16n8k32]) and [wgmma_sp_exact_dense_dot]
         (Hopper [m64nNk32]), plus [neg_wrong_metadata_mismatch].
    2. Ampere INT4 ([mma.sync.aligned.m16n8k64.row.col.s32.{s4,u4}.{s4,u4}.s32]):
       - Exact 4-bit signed/unsigned decoding bounds and 8x4-bit u32 nibble round-trip;
       - Bijectivity of A, B, and D lane maps ([mma_int4_d_lane_bijective]);
       - Single-step and K-chained exact s32 semantics ([mma_int4_chain_eq_wrap]);
       - Tight s32 overflow-free K-depth theorems ([int4_mma_chain_no_overflow],
         [int4_safe_k_threshold_no_overflow], and [int4_threshold_tight_witnesses])
         covering s4*s4 (K <= 33,554,431), s4*u4 / u4*s4 (K <= 17,895,697), and
         u4*u4 (K <= 9,544,371). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import MmaInt8Numerics MmaSparseAndInt4.
Open Scope Z_scope.

(** ** 1. 2:4 Structured Sparsity exact sparse-to-dense equivalence *)

Theorem decompress_2_4_exact : forall {V : Type} (v0 : V) (g : Z -> V) (idx0 idx1 j : Z),
  group_is_2_4_sparse v0 g idx0 idx1 ->
  0 <= j < 4 ->
  decompress_2_4_group v0 (compress_2_4_group g idx0 idx1) idx0 idx1 j = g j.
Proof.
  intros V v0 g idx0 idx1 j [[H0 [H01 H1]] Hzero] Hj.
  unfold decompress_2_4_group, compress_2_4_group; cbn [fst snd].
  destruct (Z.eqb_spec j idx0) as [->|Hne0]; [reflexivity|].
  destruct (Z.eqb_spec j idx1) as [->|Hne1]; [reflexivity|].
  symmetry. apply Hzero; assumption.
Qed.

Lemma sparse_group_dot_eq_dense : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V),
  (forall x, vadd v0 x = x) ->
  (forall x, vadd x v0 = x) ->
  (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
  (forall y, vmul v0 y = v0) ->
  forall (g b : Z -> V) (idx0 idx1 : Z),
    group_is_2_4_sparse v0 g idx0 idx1 ->
    sparse_group_dot vadd vmul (compress_2_4_group g idx0 idx1) idx0 idx1 b =
    dense_dot_k v0 vadd vmul 4%nat g b.
Proof.
  intros V v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l g b idx0 idx1 [[H0 [H01 H1]] Hzero].
  unfold sparse_group_dot, compress_2_4_group, dense_dot_k; cbn [fst snd Z.of_nat].
  rewrite Hadd0l.
  assert (Hcases :
    (idx0 = 0 /\ idx1 = 1) \/ (idx0 = 0 /\ idx1 = 2) \/ (idx0 = 0 /\ idx1 = 3) \/
    (idx0 = 1 /\ idx1 = 2) \/ (idx0 = 1 /\ idx1 = 3) \/ (idx0 = 2 /\ idx1 = 3)) by lia.
  destruct Hcases as [[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[[-> ->]|[-> ->]]]]]];
    repeat match goal with
    | |- context [g ?k] =>
        let H := fresh in
        first [ assert (H : g k = v0) by (apply Hzero; lia); rewrite H; clear H
              | fail 1 ]
    end;
    rewrite ?Hmul0l, ?Hadd0l, ?Hadd0r, ?Hadd_assoc; reflexivity.
Qed.

Lemma dense_dot_k_app : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V),
  (forall x, vadd x v0 = x) ->
  (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
  forall (m n : nat) (a b : Z -> V),
    dense_dot_k v0 vadd vmul (m + n)%nat a b =
    vadd (dense_dot_k v0 vadd vmul m a b)
         (dense_dot_k v0 vadd vmul n (fun j => a (Z.of_nat m + j)) (fun j => b (Z.of_nat m + j))).
Proof.
  intros V v0 vadd vmul Hadd0r Hadd_assoc m n a b.
  induction n as [|n IH].
  - rewrite Nat.add_0_r. cbn [dense_dot_k]. rewrite Hadd0r. reflexivity.
  - replace (m + S n)%nat with (S (m + n))%nat by lia.
    cbn [dense_dot_k]. rewrite IH, Hadd_assoc.
    replace (Z.of_nat (m + n)) with (Z.of_nat m + Z.of_nat n) by lia.
    reflexivity.
Qed.

Theorem sparse_groups_dot_eq_dense : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V),
  (forall x, vadd v0 x = x) ->
  (forall x, vadd x v0 = x) ->
  (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
  (forall y, vmul v0 y = v0) ->
  forall (ng : nat) (a b : Z -> V) (compA : Z -> V * V) (metaA : Z -> Z * Z),
    (forall g, 0 <= g < Z.of_nat ng ->
      let '(i0, i1) := metaA g in
      group_is_2_4_sparse v0 (fun j => a (4 * g + j)) i0 i1 /\
      compA g = compress_2_4_group (fun j => a (4 * g + j)) i0 i1) ->
    sparse_groups_dot v0 vadd vmul ng compA metaA b =
    dense_dot_k v0 vadd vmul (4 * ng)%nat a b.
Proof.
  intros V v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l ng a b compA metaA.
  induction ng as [|ng IH]; intros Hvalid.
  - reflexivity.
  - cbn [sparse_groups_dot].
    destruct (metaA (Z.of_nat ng)) as [i0 i1] eqn:Em.
    specialize (Hvalid (Z.of_nat ng) ltac:(lia)) as Hlast.
    rewrite Em in Hlast. destruct Hlast as [Hsp Hcomp].
    rewrite Hcomp.
    rewrite IH by (intros g Hg; apply Hvalid; lia).
    rewrite (sparse_group_dot_eq_dense v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l
               (fun j => a (4 * Z.of_nat ng + j)) (fun j => b (4 * Z.of_nat ng + j)) i0 i1 Hsp).
    replace (4 * S ng)%nat with (4 * ng + 4)%nat by lia.
    rewrite (dense_dot_k_app v0 vadd vmul Hadd0r Hadd_assoc (4 * ng)%nat 4%nat a b).
    replace (Z.of_nat (4 * ng)) with (4 * Z.of_nat ng) by lia.
    reflexivity.
Qed.

Theorem mma_sp_exact_dense_dot : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V),
  (forall x, vadd v0 x = x) ->
  (forall x, vadd x v0 = x) ->
  (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
  (forall y, vmul v0 y = v0) ->
  forall (A B C : Z -> Z -> V) (compA : Z -> Z -> V * V) (metaA : Z -> Z -> Z * Z) (lane reg : Z),
    let '(row, col) := mma_sp_d_lane lane reg in
    (forall g, 0 <= g < 8 ->
      let '(i0, i1) := metaA row g in
      group_is_2_4_sparse v0 (fun j => A row (4 * g + j)) i0 i1 /\
      compA row g = compress_2_4_group (fun j => A row (4 * g + j)) i0 i1) ->
    mma_sp_m16n8k32_step v0 vadd vmul compA metaA B C lane reg =
    vadd (C row col) (dense_dot_k v0 vadd vmul 32%nat (A row) (fun k => B k col)).
Proof.
  intros V v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l A B C compA metaA lane reg.
  unfold mma_sp_m16n8k32_step.
  destruct (mma_sp_d_lane lane reg) as [row col].
  intros Hvalid. f_equal.
  change 32%nat with (4 * 8)%nat.
  apply (sparse_groups_dot_eq_dense v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l
           8%nat (A row) (fun k => B k col) (compA row) (metaA row) Hvalid).
Qed.

Theorem wgmma_sp_exact_dense_dot : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V),
  (forall x, vadd v0 x = x) ->
  (forall x, vadd x v0 = x) ->
  (forall x y z, vadd (vadd x y) z = vadd x (vadd y z)) ->
  (forall y, vmul v0 y = v0) ->
  forall (A B C : Z -> Z -> V) (compA : Z -> Z -> V * V) (metaA : Z -> Z -> Z * Z) (tid reg : Z),
    let '(row, col) := wgmma_sp_d_lane tid reg in
    (forall g, 0 <= g < 8 ->
      let '(i0, i1) := metaA row g in
      group_is_2_4_sparse v0 (fun j => A row (4 * g + j)) i0 i1 /\
      compA row g = compress_2_4_group (fun j => A row (4 * g + j)) i0 i1) ->
    wgmma_sp_m64nNk32_step v0 vadd vmul compA metaA B C tid reg =
    vadd (C row col) (dense_dot_k v0 vadd vmul 32%nat (A row) (fun k => B k col)).
Proof.
  intros V v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l A B C compA metaA tid reg.
  unfold wgmma_sp_m64nNk32_step.
  destruct (wgmma_sp_d_lane tid reg) as [row col].
  intros Hvalid. f_equal.
  change 32%nat with (4 * 8)%nat.
  apply (sparse_groups_dot_eq_dense v0 vadd vmul Hadd0l Hadd0r Hadd_assoc Hmul0l
           8%nat (A row) (fun k => B k col) (compA row) (metaA row) Hvalid).
Qed.

(** Negative control: wrong 2:4 metadata breaks dense dot-product equivalence. *)
Theorem neg_wrong_metadata_mismatch :
  let g := fun j => if j =? 0 then 3 else if j =? 2 then 5 else 0 in
  let b := fun j => j + 1 in
  group_is_2_4_sparse 0 g 0 2 /\
  sparse_group_dot Z.add Z.mul (compress_2_4_group g 0 2) 1 3 b <>
  dense_dot_k 0 Z.add Z.mul 4%nat g b.
Proof.
  split.
  - split; [unfold meta_2_4_valid; lia|].
    intros j Hj H0 H2.
    destruct (Z.eqb_spec j 0); [lia|].
    destruct (Z.eqb_spec j 2); [lia|]. reflexivity.
  - vm_compute. discriminate.
Qed.

(** ** 2. Ampere INT4 decoding, nibble packing, and lane-map bijectivity *)

Theorem int4_max_prod_values :
  int4_max_prod Int4Signed Int4Signed = 64 /\
  int4_max_prod Int4Signed Int4Unsigned = 120 /\
  int4_max_prod Int4Unsigned Int4Signed = 120 /\
  int4_max_prod Int4Unsigned Int4Unsigned = 225.
Proof. unfold int4_max_prod, int4_max_abs; repeat split; reflexivity. Qed.

Theorem decode_int4_bounds : forall s n,
  match s with
  | Int4Signed => -8 <= decode_int4 s n <= 7 /\ Z.abs (decode_int4 s n) <= 8
  | Int4Unsigned => 0 <= decode_int4 s n <= 15 /\ Z.abs (decode_int4 s n) <= 15
  end.
Proof.
  intros [] n; unfold decode_int4;
    pose proof (Z.mod_pos_bound n 16 ltac:(lia));
    [destruct (n mod 16 <? 8) eqn:E; [apply Z.ltb_lt in E | apply Z.ltb_ge in E] |]; lia.
Qed.

Lemma decode_int4_mod16 : forall s n,
  decode_int4 s (n mod 16) = decode_int4 s n.
Proof.
  intros s n; unfold decode_int4; rewrite Z.mod_mod by lia; reflexivity.
Qed.

Lemma int4_prod_abs_bound : forall sa sb a b,
  Z.abs (decode_int4 sa a * decode_int4 sb b) <= int4_max_prod sa sb.
Proof.
  intros sa sb a b. rewrite Z.abs_mul. unfold int4_max_prod, int4_max_abs.
  pose proof (decode_int4_bounds sa a) as Ha.
  pose proof (decode_int4_bounds sb b) as Hb.
  destruct sa, sb; destruct Ha as [_ Ha], Hb as [_ Hb]; nia.
Qed.

Lemma pack_u32_nibbles_aux_range : forall f n,
  0 <= pack_u32_nibbles_aux f n < 2 ^ (4 * Z.of_nat n).
Proof.
  intros f n. induction n as [|n IH]; cbn [pack_u32_nibbles_aux].
  - change (2 ^ (4 * 0)) with 1. lia.
  - pose proof (Z.mod_pos_bound (f (Z.of_nat n)) 16 ltac:(lia)) as Hm.
    assert (Hp : 0 < 2 ^ (4 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
    replace (4 * Z.of_nat (S n)) with (4 * Z.of_nat n + 4) by lia.
    rewrite Z.pow_add_r by lia. change (2 ^ 4) with 16. nia.
Qed.

Lemma unpack_pack_u32_nibble_aux : forall f n idx,
  0 <= idx < Z.of_nat n ->
  unpack_u32_nibble (pack_u32_nibbles_aux f n) idx = f idx mod 16.
Proof.
  intros f n. induction n as [|n IH]; intros idx Hidx.
  - cbn in Hidx. lia.
  - cbn [pack_u32_nibbles_aux]. unfold unpack_u32_nibble in *.
    destruct (Z.eq_dec idx (Z.of_nat n)) as [->|Hne].
    + pose proof (pack_u32_nibbles_aux_range f n) as Hr.
      pose proof (Z.mod_pos_bound (f (Z.of_nat n)) 16 ltac:(lia)) as Hm.
      assert (Hp : 0 < 2 ^ (4 * Z.of_nat n)) by (apply Z.pow_pos_nonneg; lia).
      rewrite Z.div_add by lia. rewrite Z.div_small by lia. rewrite Z.add_0_l.
      apply Z.mod_small; lia.
    + assert (Hlt : idx < Z.of_nat n) by lia.
      assert (Hpow_split : 2 ^ (4 * Z.of_nat n) =
        16 * 2 ^ (4 * (Z.of_nat n - idx - 1)) * 2 ^ (4 * idx)).
      { change 16 with (2 ^ 4).
        rewrite <- !Z.pow_add_r by lia. f_equal. lia. }
      assert (Hp_idx : 0 < 2 ^ (4 * idx)) by (apply Z.pow_pos_nonneg; lia).
      rewrite Hpow_split.
      replace ((f (Z.of_nat n) mod 16) * (16 * 2 ^ (4 * (Z.of_nat n - idx - 1)) * 2 ^ (4 * idx)))
        with (((f (Z.of_nat n) mod 16) * 2 ^ (4 * (Z.of_nat n - idx - 1)) * 16) * 2 ^ (4 * idx)) by ring.
      rewrite Z.div_add by lia.
      rewrite Z.mod_add by lia.
      apply IH; lia.
Qed.

Theorem unpack_pack_u32_nibble : forall f idx,
  0 <= idx < 8 ->
  unpack_u32_nibble (pack_u32_nibbles f) idx = f idx mod 16.
Proof.
  intros f idx Hidx. unfold pack_u32_nibbles.
  apply unpack_pack_u32_nibble_aux; lia.
Qed.

Theorem mma_int4_a_lane_bijective :
  (forall lane reg nib, 0 <= lane < 32 -> 0 <= reg < 4 -> 0 <= nib < 8 ->
    let '(row, k) := mma_int4_a_lane lane reg nib in
    0 <= row < 16 /\ 0 <= k < 64 /\ mma_int4_a_inv row k = (lane, reg, nib)) /\
  (forall row k, 0 <= row < 16 -> 0 <= k < 64 ->
    let '(lane, reg, nib) := mma_int4_a_inv row k in
    0 <= lane < 32 /\ 0 <= reg < 4 /\ 0 <= nib < 8 /\ mma_int4_a_lane lane reg nib = (row, k)).
Proof.
  split.
  - intros lane reg nib Hl Hr Hn.
    unfold mma_int4_a_lane, mma_int4_a_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)); pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    pose proof (Z.div_mod reg 2 ltac:(lia)); pose proof (Z.mod_pos_bound reg 2 ltac:(lia)).
    assert (Hrow_lo : 0 <= lane / 4 < 8) by lia.
    assert (Hreg_hi : 0 <= reg / 2 < 2) by lia.
    repeat split; try lia.
    f_equal; [f_equal|].
    + replace (lane / 4 + 8 * (reg mod 2)) with (lane / 4 + (reg mod 2) * 8) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (lane / 4) 8) by lia.
      replace (32 * (reg / 2) + 8 * (lane mod 4) + nib)
        with ((8 * (lane mod 4) + nib) + (reg / 2) * 32) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (8 * (lane mod 4) + nib) 32) by lia.
      replace (8 * (lane mod 4) + nib) with (nib + (lane mod 4) * 8) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small nib 8) by lia. lia.
    + replace (lane / 4 + 8 * (reg mod 2)) with (lane / 4 + (reg mod 2) * 8) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (lane / 4) 8) by lia.
      replace (32 * (reg / 2) + 8 * (lane mod 4) + nib)
        with ((8 * (lane mod 4) + nib) + (reg / 2) * 32) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (8 * (lane mod 4) + nib) 32) by lia. lia.
    + replace (32 * (reg / 2) + 8 * (lane mod 4) + nib)
        with (nib + (4 * (reg / 2) + (lane mod 4)) * 8) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small nib 8) by lia. reflexivity.
  - intros row k Hr Hk.
    unfold mma_int4_a_inv, mma_int4_a_lane.
    pose proof (Z.div_mod row 8 ltac:(lia)); pose proof (Z.mod_pos_bound row 8 ltac:(lia)).
    pose proof (Z.div_mod k 32 ltac:(lia)); pose proof (Z.mod_pos_bound k 32 ltac:(lia)).
    pose proof (Z.div_mod (k mod 32) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (k mod 32) 8 ltac:(lia)).
    assert (Hmod8 : (k mod 32) mod 8 = k mod 8).
    { replace k with (k mod 32 + (k / 32 * 4) * 8) at 2 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    repeat split; try lia.
    f_equal.
    + replace (4 * (row mod 8) + (k mod 32) / 8)
        with ((k mod 32) / 8 + (row mod 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small ((k mod 32) / 8) 4) by lia.
      replace (row / 8 + 2 * (k / 32)) with (row / 8 + (k / 32) * 2) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (row / 8) 2) by lia. lia.
    + replace (row / 8 + 2 * (k / 32)) with (row / 8 + (k / 32) * 2) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (row / 8) 2) by lia.
      replace (4 * (row mod 8) + (k mod 32) / 8)
        with ((k mod 32) / 8 + (row mod 8) * 4) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small ((k mod 32) / 8) 4) by lia. lia.
Qed.

Theorem mma_int4_b_lane_bijective :
  (forall lane reg nib, 0 <= lane < 32 -> 0 <= reg < 2 -> 0 <= nib < 8 ->
    let '(k, col) := mma_int4_b_lane lane reg nib in
    0 <= k < 64 /\ 0 <= col < 8 /\ mma_int4_b_inv k col = (lane, reg, nib)) /\
  (forall k col, 0 <= k < 64 -> 0 <= col < 8 ->
    let '(lane, reg, nib) := mma_int4_b_inv k col in
    0 <= lane < 32 /\ 0 <= reg < 2 /\ 0 <= nib < 8 /\ mma_int4_b_lane lane reg nib = (k, col)).
Proof.
  split.
  - intros lane reg nib Hl Hr Hn.
    unfold mma_int4_b_lane, mma_int4_b_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)); pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    repeat split; try lia.
    f_equal; [f_equal|].
    + replace (32 * reg + 8 * (lane mod 4) + nib)
        with ((8 * (lane mod 4) + nib) + reg * 32) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (8 * (lane mod 4) + nib) 32) by lia.
      replace (8 * (lane mod 4) + nib) with (nib + (lane mod 4) * 8) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small nib 8) by lia. lia.
    + replace (32 * reg + 8 * (lane mod 4) + nib)
        with ((8 * (lane mod 4) + nib) + reg * 32) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (8 * (lane mod 4) + nib) 32) by lia. lia.
    + replace (32 * reg + 8 * (lane mod 4) + nib)
        with (nib + (4 * reg + (lane mod 4)) * 8) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small nib 8) by lia. reflexivity.
  - intros k col Hk Hc.
    unfold mma_int4_b_inv, mma_int4_b_lane.
    pose proof (Z.div_mod k 32 ltac:(lia)); pose proof (Z.mod_pos_bound k 32 ltac:(lia)).
    pose proof (Z.div_mod (k mod 32) 8 ltac:(lia)); pose proof (Z.mod_pos_bound (k mod 32) 8 ltac:(lia)).
    assert (Hmod8 : (k mod 32) mod 8 = k mod 8).
    { replace k with (k mod 32 + (k / 32 * 4) * 8) at 2 by lia.
      rewrite Z.mod_add by lia. reflexivity. }
    repeat split; try lia.
    f_equal.
    + replace (4 * col + (k mod 32) / 8) with ((k mod 32) / 8 + col * 4) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small ((k mod 32) / 8) 4) by lia. lia.
    + replace (4 * col + (k mod 32) / 8) with ((k mod 32) / 8 + col * 4) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small ((k mod 32) / 8) 4) by lia. lia.
Qed.

Definition mma_int4_d_inv (row col : Z) : Z * Z :=
  (4 * (row mod 8) + col / 2, 2 * (row / 8) + col mod 2).

Theorem mma_int4_d_lane_bijective :
  (forall lane reg, 0 <= lane < 32 -> 0 <= reg < 4 ->
    let '(row, col) := mma_int4_d_lane lane reg in
    0 <= row < 16 /\ 0 <= col < 8 /\ mma_int4_d_inv row col = (lane, reg)) /\
  (forall row col, 0 <= row < 16 -> 0 <= col < 8 ->
    let '(lane, reg) := mma_int4_d_inv row col in
    0 <= lane < 32 /\ 0 <= reg < 4 /\ mma_int4_d_lane lane reg = (row, col)).
Proof.
  split.
  - intros lane reg Hl Hr.
    unfold mma_int4_d_lane, mma_int4_d_inv.
    pose proof (Z.div_mod lane 4 ltac:(lia)); pose proof (Z.mod_pos_bound lane 4 ltac:(lia)).
    pose proof (Z.div_mod reg 2 ltac:(lia)); pose proof (Z.mod_pos_bound reg 2 ltac:(lia)).
    repeat split; try lia.
    f_equal.
    + replace (lane / 4 + 8 * (reg / 2)) with (lane / 4 + (reg / 2) * 8) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (lane / 4) 8) by lia.
      replace (2 * (lane mod 4) + reg mod 2) with (reg mod 2 + (lane mod 4) * 2) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (reg mod 2) 2) by lia. lia.
    + replace (lane / 4 + 8 * (reg / 2)) with (lane / 4 + (reg / 2) * 8) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (lane / 4) 8) by lia.
      replace (2 * (lane mod 4) + reg mod 2) with (reg mod 2 + (lane mod 4) * 2) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (reg mod 2) 2) by lia. lia.
  - intros row col Hr Hc.
    unfold mma_int4_d_inv, mma_int4_d_lane.
    pose proof (Z.div_mod row 8 ltac:(lia)); pose proof (Z.mod_pos_bound row 8 ltac:(lia)).
    pose proof (Z.div_mod col 2 ltac:(lia)); pose proof (Z.mod_pos_bound col 2 ltac:(lia)).
    repeat split; try lia.
    f_equal.
    + replace (4 * (row mod 8) + col / 2) with (col / 2 + (row mod 8) * 4) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (col / 2) 4) by lia.
      replace (2 * (row / 8) + col mod 2) with (col mod 2 + (row / 8) * 2) by ring.
      rewrite Z.div_add by lia; rewrite (Z.div_small (col mod 2) 2) by lia. lia.
    + replace (4 * (row mod 8) + col / 2) with (col / 2 + (row mod 8) * 4) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (col / 2) 4) by lia.
      replace (2 * (row / 8) + col mod 2) with (col mod 2 + (row / 8) * 2) by ring.
      rewrite Z.mod_add by lia; rewrite (Z.mod_small (col mod 2) 2) by lia. lia.
Qed.

(** ** 3. Exact INT4 single-step, K-chain wrapping, and tight s32 overflow-freedom *)

Lemma mma_int4_frag_read_a_load : forall sa A row k,
  0 <= row < 16 -> 0 <= k < 64 ->
  mma_int4_frag_read_a sa (mma_int4_load_a_frag A) row k = decode_int4 sa (A row k).
Proof.
  intros sa A row k Hr Hk.
  unfold mma_int4_frag_read_a, mma_int4_load_a_frag, decode_u32_nibble.
  pose proof (proj2 mma_int4_a_lane_bijective row k Hr Hk) as Hinv.
  destruct (mma_int4_a_inv row k) as [[lane reg] nib].
  destruct Hinv as [_ [_ [Hn Hlane]]].
  rewrite unpack_pack_u32_nibble by exact Hn.
  rewrite Hlane, decode_int4_mod16. reflexivity.
Qed.

Lemma mma_int4_frag_read_b_load : forall sb B k col,
  0 <= k < 64 -> 0 <= col < 8 ->
  mma_int4_frag_read_b sb (mma_int4_load_b_frag B) k col = decode_int4 sb (B k col).
Proof.
  intros sb B k col Hk Hc.
  unfold mma_int4_frag_read_b, mma_int4_load_b_frag, decode_u32_nibble.
  pose proof (proj2 mma_int4_b_lane_bijective k col Hk Hc) as Hinv.
  destruct (mma_int4_b_inv k col) as [[lane reg] nib].
  destruct Hinv as [_ [_ [Hn Hlane]]].
  rewrite unpack_pack_u32_nibble by exact Hn.
  rewrite Hlane, decode_int4_mod16. reflexivity.
Qed.

Lemma dense_dot_k_ext : forall {V : Type} (v0 : V) (vadd vmul : V -> V -> V)
    (k : nat) (a1 a2 b1 b2 : Z -> V),
  (forall i, 0 <= i < Z.of_nat k -> a1 i = a2 i /\ b1 i = b2 i) ->
  dense_dot_k v0 vadd vmul k a1 b1 = dense_dot_k v0 vadd vmul k a2 b2.
Proof.
  intros V v0 vadd vmul k a1 a2 b1 b2.
  induction k as [|k IH]; intros Hext; [reflexivity|].
  cbn [dense_dot_k].
  destruct (Hext (Z.of_nat k) ltac:(lia)) as [Ha Hb].
  rewrite Ha, Hb, IH by (intros i Hi; apply Hext; lia). reflexivity.
Qed.

Lemma dense_dot_int4_eq_range : forall sa sb k0 k a b,
  dense_dot_k 0 Z.add Z.mul k
    (fun i => decode_int4 sa (a (k0 + i)))
    (fun i => decode_int4 sb (b (k0 + i))) =
  int4_dot_range_Z sa sb k0 k a b.
Proof.
  intros sa sb k0 k a b. induction k as [|k IH]; [reflexivity|].
  cbn [dense_dot_k int4_dot_range_Z]. rewrite IH. reflexivity.
Qed.

Lemma int4_dot_range_split : forall sa sb k0 m n a b,
  int4_dot_range_Z sa sb k0 (m + n)%nat a b =
  int4_dot_range_Z sa sb k0 m a b +
  int4_dot_range_Z sa sb (k0 + Z.of_nat m) n a b.
Proof.
  intros sa sb k0 m n a b. induction n as [|n IH].
  - rewrite Nat.add_0_r. cbn [int4_dot_range_Z]. lia.
  - replace (m + S n)%nat with (S (m + n))%nat by lia.
    cbn [int4_dot_range_Z]. rewrite IH.
    replace (k0 + Z.of_nat (m + n)) with (k0 + Z.of_nat m + Z.of_nat n) by lia.
    lia.
Qed.

Lemma wrap_s32_exact : forall x,
  in_s32_range x -> wrap_s32 x = x.
Proof.
  intros x Hx. unfold wrap_s32, in_s32_range, s32_min, s32_max, s32_modulus in *.
  change (2 ^ 31) with 2147483648 in *.
  change (2 ^ 32) with 4294967296 in *.
  destruct (Z.lt_ge_cases x 0) as [Hneg|Hnn].
  - assert (Hm : x mod 4294967296 = x + 4294967296).
    { replace x with ((x + 4294967296) + (-1) * 4294967296) at 1 by lia.
      rewrite Z.mod_add, Z.mod_small by lia. reflexivity. }
    rewrite Hm. destruct (Z.ltb_spec (x + 4294967296) 2147483648); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x 2147483648); lia.
Qed.

Lemma wrap_s32_add_l : forall x y,
  wrap_s32 (wrap_s32 x + y) = wrap_s32 (x + y).
Proof.
  intros x y. unfold wrap_s32, s32_modulus.
  change (2 ^ 31) with 2147483648. change (2 ^ 32) with 4294967296.
  destruct (x mod 4294967296 <? 2147483648).
  - rewrite Z.add_mod_idemp_l by lia. reflexivity.
  - replace (x mod 4294967296 - 4294967296 + y)
      with ((x mod 4294967296 + y) + (-1) * 4294967296) by ring.
    rewrite Z.mod_add, Z.add_mod_idemp_l by lia. reflexivity.
Qed.

Theorem mma_int4_chain_eq_wrap : forall sa sb A B C k_tiles lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int4_d_lane lane reg in
  mma_int4_chain_s32 sa sb A B C k_tiles lane reg =
  wrap_s32 (C row col + int4_dot_range_Z sa sb 0 (64 * k_tiles)%nat (A row) (fun k => B k col)).
Proof.
  intros sa sb A B C k_tiles lane reg Hl Hr.
  pose proof (proj1 mma_int4_d_lane_bijective lane reg Hl Hr) as Hrc.
  destruct (mma_int4_d_lane lane reg) as [row col] eqn:Erc.
  destruct Hrc as [Hrow [Hcol _]].
  induction k_tiles as [|t IH].
  - cbn [mma_int4_chain_s32 int4_dot_range_Z]. rewrite Erc, Z.add_0_r. reflexivity.
  - cbn [mma_int4_chain_s32]. unfold mma_int4_step_s32. rewrite Erc, IH, wrap_s32_add_l.
    rewrite (dense_dot_k_ext 0 Z.add Z.mul 64%nat _
      (fun k => decode_int4 sa (A row (64 * Z.of_nat t + k))) _
      (fun k => decode_int4 sb (B (64 * Z.of_nat t + k) col))).
    + rewrite (dense_dot_int4_eq_range sa sb (64 * Z.of_nat t) 64%nat (A row) (fun x => B x col)).
      replace (64 * S t)%nat with (64 * t + 64)%nat by lia.
      rewrite int4_dot_range_split.
      replace (0 + Z.of_nat (64 * t)) with (64 * Z.of_nat t) by lia.
      rewrite Z.add_assoc. reflexivity.
    + intros i Hi. split.
      * apply (mma_int4_frag_read_a_load sa (fun r k => A r (64 * Z.of_nat t + k)) row i); lia.
      * apply (mma_int4_frag_read_b_load sb (fun k c => B (64 * Z.of_nat t + k) c) i col); lia.
Qed.

Lemma int4_dot_range_abs_bound : forall sa sb k0 k a b,
  Z.abs (int4_dot_range_Z sa sb k0 k a b) <= Z.of_nat k * int4_max_prod sa sb.
Proof.
  intros sa sb k0 k a b. induction k as [|k IH].
  - cbn [int4_dot_range_Z Z.of_nat]. lia.
  - cbn [int4_dot_range_Z].
    pose proof (int4_prod_abs_bound sa sb (a (k0 + Z.of_nat k)) (b (k0 + Z.of_nat k))) as Hp.
    replace (Z.of_nat (S k)) with (Z.of_nat k + 1) by lia.
    pose proof (Z.abs_triangle (int4_dot_range_Z sa sb k0 k a b)
      (decode_int4 sa (a (k0 + Z.of_nat k)) * decode_int4 sb (b (k0 + Z.of_nat k)))).
    lia.
Qed.

Theorem int4_mma_chain_no_overflow : forall sa sb A B C k_tiles lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  let '(row, col) := mma_int4_d_lane lane reg in
  Z.abs (C row col) + Z.of_nat (64 * k_tiles) * int4_max_prod sa sb <= s32_max ->
  mma_int4_chain_s32 sa sb A B C k_tiles lane reg =
  C row col + int4_dot_range_Z sa sb 0 (64 * k_tiles)%nat (A row) (fun k => B k col).
Proof.
  intros sa sb A B C k_tiles lane reg Hl Hr.
  pose proof (mma_int4_chain_eq_wrap sa sb A B C k_tiles lane reg Hl Hr) as Hwrap.
  destruct (mma_int4_d_lane lane reg) as [row col].
  intros Hbound. rewrite Hwrap. apply wrap_s32_exact.
  pose proof (int4_dot_range_abs_bound sa sb 0 (64 * k_tiles)%nat (A row) (fun k => B k col)) as Hdot.
  unfold in_s32_range, s32_min, s32_max in *.
  change (2 ^ 31) with 2147483648 in *. lia.
Qed.

Theorem int4_safe_k_threshold_no_overflow : forall sa sb A B k_tiles lane reg,
  0 <= lane < 32 -> 0 <= reg < 4 ->
  Z.of_nat (64 * k_tiles) <= int4_safe_k_threshold sa sb ->
  let '(row, col) := mma_int4_d_lane lane reg in
  mma_int4_chain_s32 sa sb A B (fun _ _ => 0) k_tiles lane reg =
  int4_dot_range_Z sa sb 0 (64 * k_tiles)%nat (A row) (fun k => B k col).
Proof.
  intros sa sb A B k_tiles lane reg Hl Hr Hk.
  pose proof (int4_mma_chain_no_overflow sa sb A B (fun _ _ => 0) k_tiles lane reg Hl Hr) as Hno.
  destruct (mma_int4_d_lane lane reg) as [row col].
  rewrite Hno; [lia|].
  unfold int4_safe_k_threshold, int4_max_prod, int4_max_abs, s32_max in *.
  change (2 ^ 31) with 2147483648 in *.
  destruct sa, sb; lia.
Qed.

(** Tightness witnesses: threshold + 1 overflows [s32] on worst-case nibble pairs. *)
Theorem int4_threshold_tight_witnesses :
  (int4_safe_k_threshold Int4Signed Int4Signed * 64 <= s32_max /\
   (int4_safe_k_threshold Int4Signed Int4Signed + 1) * 64 > s32_max) /\
  (s32_min <= int4_safe_k_threshold Int4Signed Int4Unsigned * (-120) /\
   (int4_safe_k_threshold Int4Signed Int4Unsigned + 1) * (-120) < s32_min) /\
  (int4_safe_k_threshold Int4Unsigned Int4Unsigned * 225 <= s32_max /\
   (int4_safe_k_threshold Int4Unsigned Int4Unsigned + 1) * 225 > s32_max).
Proof.
  unfold int4_safe_k_threshold, s32_min, s32_max.
  change (2 ^ 31) with 2147483648. lia.
Qed.
