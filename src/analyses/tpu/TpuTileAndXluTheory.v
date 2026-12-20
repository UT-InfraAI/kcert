(** * Derived Proofs for Google TPU Tile Addressing, BF16 Packing, XLU Transpose,
      Static Tile Peeling, and MXU Zero-Padding.

    All theorems in this module are derived without axioms or admitted proofs:
    - [(8, 128)] VREG tile-atom addressing bijection ([tpu_tile_addr_injective],
      [tpu_tile_addr_surjective])
    - [(2, 8, 128)] BF16 packing injectivity ([tpu_bf16_pack_addr_injective])
    - XLU [8 x 128] transpose involution ([tpu_xlu_transpose_idx_involution])
      and transposed linear index injectivity
    - Static tile peeling ([128] / [256]) validity, completeness, ordering,
      and pairwise disjointness
    - Zero-padded systolic MXU dot-product equivalence ([tpu_zero_padded_mxu_dot_eq])
    - Negative control ([neg_v5e_rejects_mxu_256]). *)

From Stdlib Require Import ZArith.ZArith Lists.List Arith.PeanoNat Bool.Bool Lia.
From Kcert.Spec.target Require Import TpuScratchpad TpuMxuNumerics.
Import ListNotations.

(** ** (8, 128) VREG tile-atom addressing bijection *)

Section TileAndXlu.
Open Scope Z_scope.

Theorem tpu_tile_addr_bounds : forall s l,
  0 <= s < tpu_vreg_sublanes ->
  0 <= l < tpu_vreg_lanes ->
  0 <= tpu_tile_addr s l < tpu_vreg_fp32_elems.
Proof.
  intros s l Hs Hl.
  unfold tpu_tile_addr, tpu_vreg_sublanes, tpu_vreg_lanes, tpu_vreg_fp32_elems in *.
  lia.
Qed.

Theorem tpu_tile_addr_injective : forall s1 l1 s2 l2,
  0 <= s1 < tpu_vreg_sublanes ->
  0 <= l1 < tpu_vreg_lanes ->
  0 <= s2 < tpu_vreg_sublanes ->
  0 <= l2 < tpu_vreg_lanes ->
  tpu_tile_addr s1 l1 = tpu_tile_addr s2 l2 ->
  s1 = s2 /\ l1 = l2.
Proof.
  intros s1 l1 s2 l2 Hs1 Hl1 Hs2 Hl2 Heq.
  unfold tpu_tile_addr, tpu_vreg_sublanes, tpu_vreg_lanes in *.
  lia.
Qed.

Theorem tpu_tile_addr_surjective : forall idx,
  0 <= idx < tpu_vreg_fp32_elems ->
  let s := idx / tpu_vreg_lanes in
  let l := idx mod tpu_vreg_lanes in
  0 <= s < tpu_vreg_sublanes /\
  0 <= l < tpu_vreg_lanes /\
  tpu_tile_addr s l = idx.
Proof.
  intros idx Hidx s l.
  unfold s, l, tpu_tile_addr, tpu_vreg_sublanes, tpu_vreg_lanes, tpu_vreg_fp32_elems in *.
  pose proof (Z.div_mod idx 128 ltac:(lia)) as Hdm.
  pose proof (Z.mod_pos_bound idx 128 ltac:(lia)) as Hmb.
  lia.
Qed.

(** ** (2, 8, 128) BF16 packing injectivity *)

Theorem tpu_bf16_pack_addr_bounds : forall h s l,
  0 <= h < tpu_bf16_packing ->
  0 <= s < tpu_vreg_sublanes ->
  0 <= l < tpu_vreg_lanes ->
  0 <= tpu_bf16_pack_addr h s l < tpu_bf16_packing * tpu_vreg_fp32_elems.
Proof.
  intros h s l Hh Hs Hl.
  unfold tpu_bf16_pack_addr, tpu_tile_addr,
         tpu_bf16_packing, tpu_vreg_sublanes, tpu_vreg_lanes, tpu_vreg_fp32_elems in *.
  lia.
Qed.

Theorem tpu_bf16_pack_addr_injective : forall h1 s1 l1 h2 s2 l2,
  0 <= h1 < tpu_bf16_packing ->
  0 <= s1 < tpu_vreg_sublanes ->
  0 <= l1 < tpu_vreg_lanes ->
  0 <= h2 < tpu_bf16_packing ->
  0 <= s2 < tpu_vreg_sublanes ->
  0 <= l2 < tpu_vreg_lanes ->
  tpu_bf16_pack_addr h1 s1 l1 = tpu_bf16_pack_addr h2 s2 l2 ->
  h1 = h2 /\ s1 = s2 /\ l1 = l2.
Proof.
  intros h1 s1 l1 h2 s2 l2 Hh1 Hs1 Hl1 Hh2 Hs2 Hl2 Heq.
  unfold tpu_bf16_pack_addr, tpu_tile_addr,
         tpu_bf16_packing, tpu_vreg_sublanes, tpu_vreg_lanes, tpu_vreg_fp32_elems in *.
  lia.
Qed.

(** ** XLU 8x128 transpose involution *)

Theorem tpu_xlu_transpose_idx_involution : forall p,
  tpu_xlu_transpose_idx (tpu_xlu_transpose_idx p) = p.
Proof.
  intros [r c]. reflexivity.
Qed.

Theorem tpu_xlu_transpose_idx_bounds : forall s l,
  0 <= s < tpu_vreg_sublanes ->
  0 <= l < tpu_vreg_lanes ->
  let '(l', s') := tpu_xlu_transpose_idx (s, l) in
  0 <= l' < tpu_vreg_lanes /\ 0 <= s' < tpu_vreg_sublanes.
Proof.
  intros s l Hs Hl. cbn. split; assumption.
Qed.

Theorem tpu_xlu_transposed_addr_injective : forall l1 s1 l2 s2,
  0 <= l1 < tpu_vreg_lanes ->
  0 <= s1 < tpu_vreg_sublanes ->
  0 <= l2 < tpu_vreg_lanes ->
  0 <= s2 < tpu_vreg_sublanes ->
  tpu_xlu_transposed_addr l1 s1 = tpu_xlu_transposed_addr l2 s2 ->
  l1 = l2 /\ s1 = s2.
Proof.
  intros l1 s1 l2 s2 Hl1 Hs1 Hl2 Hs2 Heq.
  unfold tpu_xlu_transposed_addr, tpu_vreg_sublanes, tpu_vreg_lanes in *.
  lia.
Qed.

End TileAndXlu.

(** ** Static tile peeling (128 / 256) completeness and disjointness *)

Section TilePeeling.
Open Scope nat_scope.

Definition tpu_peel_tiles (dim step : nat) : list (nat * nat) :=
  if Nat.eqb step 0 then []
  else
    let full := dim / step in
    let rem := dim mod step in
    let full_tiles := map (fun i => (i * step, step)) (seq 0 full) in
    if Nat.eqb rem 0 then full_tiles
    else full_tiles ++ [(full * step, rem)].

Theorem tpu_peel_tiles_valid : forall dim step s l,
  0 < step ->
  In (s, l) (tpu_peel_tiles dim step) ->
  1 <= l <= step /\ s + l <= dim.
Proof.
  intros dim step s l Hstep Hin.
  unfold tpu_peel_tiles in Hin.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod dim step ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound dim step ltac:(lia)) as Hmod.
  destruct (Nat.eqb_spec (dim mod step) 0) as [Hrem|Hrem].
  - apply in_map_iff in Hin. destruct Hin as [i [Heq Hseq]].
    apply in_seq in Hseq. inversion Heq; subst. nia.
  - apply in_app_iff in Hin. destruct Hin as [Hfull|Htail].
    + apply in_map_iff in Hfull. destruct Hfull as [i [Heq Hseq]].
      apply in_seq in Hseq. inversion Heq; subst. nia.
    + cbn in Htail. destruct Htail as [Heq|[]].
      inversion Heq; subst. nia.
Qed.

Theorem tpu_peel_tiles_complete : forall dim step x,
  0 < step ->
  x < dim ->
  exists s l, In (s, l) (tpu_peel_tiles dim step) /\ s <= x < s + l.
Proof.
  intros dim step x Hstep Hx.
  unfold tpu_peel_tiles.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  pose proof (Nat.div_mod dim step ltac:(lia)) as Hdm.
  pose proof (Nat.mod_upper_bound dim step ltac:(lia)) as Hmod.
  pose proof (Nat.div_mod x step ltac:(lia)) as Hxdm.
  pose proof (Nat.mod_upper_bound x step ltac:(lia)) as Hxmod.
  destruct (Nat.lt_ge_cases (x / step) (dim / step)) as [Hlt|Hge].
  - exists ((x / step) * step), step. split.
    + destruct (Nat.eqb (dim mod step) 0).
      * apply in_map_iff. exists (x / step). split; [reflexivity|apply in_seq; lia].
      * apply in_app_iff. left. apply in_map_iff. exists (x / step). split; [reflexivity|apply in_seq; lia].
    + nia.
  - assert (Hq : x / step = dim / step) by nia.
    assert (Hrem : dim mod step <> 0) by nia.
    destruct (Nat.eqb_spec (dim mod step) 0) as [Hz|_]; [contradiction|].
    exists ((dim / step) * step), (dim mod step). split.
    + apply in_app_iff. right. left. reflexivity.
    + nia.
Qed.

Local Lemma nth_map_seq : forall {A : Type} (f : nat -> A) len i d,
  i < len ->
  nth i (map f (seq 0 len)) d = f i.
Proof.
  intros A f len i d Hi.
  rewrite nth_indep with (d' := f 0); [|rewrite length_map, length_seq; exact Hi].
  rewrite map_nth, seq_nth; [reflexivity|exact Hi].
Qed.

Theorem tpu_peel_tiles_ordered : forall dim step i1 i2,
  0 < step ->
  i1 < i2 ->
  i2 < length (tpu_peel_tiles dim step) ->
  let '(s1, l1) := nth i1 (tpu_peel_tiles dim step) (0, 0) in
  let '(s2, l2) := nth i2 (tpu_peel_tiles dim step) (0, 0) in
  s1 + l1 <= s2.
Proof.
  intros dim step i1 i2 Hstep Hlt Hlen.
  unfold tpu_peel_tiles in *.
  destruct (Nat.eqb_spec step 0) as [->|_]; [lia|].
  set (full := dim / step) in *.
  set (rem := dim mod step) in *.
  destruct (Nat.eqb_spec rem 0) as [Hrem|Hrem].
  - rewrite length_map, length_seq in Hlen.
    rewrite !nth_map_seq by lia. nia.
  - rewrite length_app, length_map, length_seq in Hlen. cbn [length] in Hlen.
    rewrite app_nth1 by (rewrite length_map, length_seq; lia).
    rewrite nth_map_seq by lia.
    destruct (Nat.lt_ge_cases i2 full) as [Hi2|Hi2].
    + rewrite app_nth1 by (rewrite length_map, length_seq; lia).
      rewrite nth_map_seq by lia. nia.
    + rewrite app_nth2 by (rewrite length_map, length_seq; lia).
      rewrite length_map, length_seq.
      replace (i2 - full) with 0 by lia. cbn [nth]. nia.
Qed.

Theorem tpu_peel_tiles_disjoint : forall dim step i1 i2 x,
  0 < step ->
  i1 <> i2 ->
  i1 < length (tpu_peel_tiles dim step) ->
  i2 < length (tpu_peel_tiles dim step) ->
  let '(s1, l1) := nth i1 (tpu_peel_tiles dim step) (0, 0) in
  let '(s2, l2) := nth i2 (tpu_peel_tiles dim step) (0, 0) in
  ~ (s1 <= x < s1 + l1 /\ s2 <= x < s2 + l2).
Proof.
  intros dim step i1 i2 x Hstep Hneq H1 H2.
  destruct (Nat.lt_ge_cases i1 i2) as [Hlt|Hge].
  - pose proof (tpu_peel_tiles_ordered dim step i1 i2 Hstep Hlt H2) as Hord.
    destruct (nth i1 (tpu_peel_tiles dim step) (0, 0)) as [s1 l1].
    destruct (nth i2 (tpu_peel_tiles dim step) (0, 0)) as [s2 l2].
    lia.
  - assert (Hgt : i2 < i1) by lia.
    pose proof (tpu_peel_tiles_ordered dim step i2 i1 Hstep Hgt H1) as Hord.
    destruct (nth i1 (tpu_peel_tiles dim step) (0, 0)) as [s1 l1].
    destruct (nth i2 (tpu_peel_tiles dim step) (0, 0)) as [s2 l2].
    lia.
Qed.

Theorem tpu_peel_mxu_tiles_complete : forall g dim x,
  x < dim ->
  exists s l,
    In (s, l) (tpu_peel_tiles dim (Z.to_nat (tpu_mxu_dim g))) /\
    1 <= l <= Z.to_nat (tpu_mxu_dim g) /\
    s <= x < s + l.
Proof.
  intros g dim x Hx.
  assert (Hstep : 0 < Z.to_nat (tpu_mxu_dim g)) by (destruct g; cbn; lia).
  destruct (tpu_peel_tiles_complete dim (Z.to_nat (tpu_mxu_dim g)) x Hstep Hx)
    as [s [l [Hin Hrng]]].
  pose proof (tpu_peel_tiles_valid dim (Z.to_nat (tpu_mxu_dim g)) s l Hstep Hin) as [Hval _].
  exists s, l. auto.
Qed.

(** ** Zero-padded systolic MXU dot product preservation *)

Local Lemma fold_right_Zadd_app : forall l1 l2,
  (fold_right Z.add 0 (l1 ++ l2) = fold_right Z.add 0 l1 + fold_right Z.add 0 l2)%Z.
Proof.
  induction l1 as [|a l1 IH]; intros l2; cbn; [lia|rewrite IH; lia].
Qed.

Local Lemma fold_right_Zadd_zeros : forall l,
  Forall (fun v => v = 0%Z) l ->
  fold_right Z.add 0%Z l = 0%Z.
Proof.
  induction l as [|a l IH]; intros Hall; cbn; [reflexivity|].
  inversion Hall; subst. rewrite IH; [lia|assumption].
Qed.

Theorem tpu_zero_padded_mxu_dot_eq : forall dim k_active a b,
  k_active <= dim ->
  tpu_padded_mxu_dot dim k_active a b = tpu_exact_dot k_active a b.
Proof.
  intros dim k_active a b Hle.
  unfold tpu_padded_mxu_dot, tpu_exact_dot.
  replace dim with (k_active + (dim - k_active)) by lia.
  rewrite seq_app, map_app, fold_right_Zadd_app.
  replace (map (fun k => (tpu_zero_pad k_active a k * tpu_zero_pad k_active b k)%Z) (seq 0 k_active))
    with (map (fun k => (a k * b k)%Z) (seq 0 k_active)).
  - assert (Hz :
      fold_right Z.add 0%Z
        (map (fun k => (tpu_zero_pad k_active a k * tpu_zero_pad k_active b k)%Z)
             (seq (0 + k_active) (dim - k_active))) = 0%Z).
    { apply fold_right_Zadd_zeros, Forall_map, Forall_forall.
      intros k Hk. apply in_seq in Hk. unfold tpu_zero_pad.
      destruct (Nat.ltb_spec k k_active); [lia|reflexivity]. }
    rewrite Hz. apply Z.add_0_r.
  - apply map_ext_in. intros k Hk. apply in_seq in Hk.
    unfold tpu_zero_pad. destruct (Nat.ltb_spec k k_active); [reflexivity|lia].
Qed.

(** ** Negative controls *)

Theorem neg_v5e_rejects_mxu_256 :
  let geom256 := {| tmg_m := 256; tmg_n := 256; tmg_k := 256 |} in
  tpu_mxu_geom_validb TpuV5e geom256 = false /\
  tpu_mxu_geom_validb TpuV6e geom256 = true.
Proof.
  vm_compute. split; reflexivity.
Qed.

End TilePeeling.
