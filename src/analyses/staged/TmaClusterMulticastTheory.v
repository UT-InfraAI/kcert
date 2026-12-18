(** * Derived Theory for Multi-CTA 2D/3D Hopper Cluster TMA Multicast (sm_90a)

    Zero-axiom proofs ([Closed under the global context]) over
    [Kcert.Spec.target.TmaClusterMulticast] and [Kcert.Spec.target.PtxClusterDsmem]:
    - Exact bitmask characterization, bounds, and popcount of strided multicast masks;
    - Exact row/col broadcast coverage ([tma_row_multicast_covers_row],
      [tma_col_multicast_covers_col]) and mask validity for all 2D/3D Hopper clusters;
    - Pairwise disjointness across distinct rows/cols ([tma_row_multicast_disjoint],
      [tma_col_multicast_disjoint]) and unique row-column intersection;
    - HBM bandwidth amplification factor ([popcount = cx] for A-row, [cy] for B-col,
      saving [1 - 1/cx] and [1 - 1/cy] HBM traffic on [2x2], [4x2], [4x4] clusters);
    - Conditional hardware delivery/framing corollary under
      [h100_tma_cluster_multicast_conformance];
    - 2-CTA backward compatibility ([tma_multicast_2cta_special_case], matching
      [(2, 1, 1)] mask [0b11 = 3] and [Kcert.Spec.target.TmaMulticast]). *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.target Require Import PtxClusterDsmem TmaMulticast TmaClusterMulticast.
From Kcert.Analyses.staged Require Import ClusterDsmemTheory.
Import ListNotations.
Local Open Scope nat_scope.

(** ** 1. Strided Bitmask Characterization, Bounds, and Popcount *)

Fixpoint tma_mask_popcount (n : nat) (mask : Z) : nat :=
  match n with
  | O => O
  | S k => (if Z.testbit mask (Z.of_nat k) then 1%nat else 0%nat) + tma_mask_popcount k mask
  end.

Lemma shiftl_1_testbit : forall b k : nat,
  Z.testbit (Z.shiftl 1%Z (Z.of_nat b)) (Z.of_nat k) = (k =? b).
Proof.
  intros b k.
  rewrite Z.shiftl_spec by lia.
  destruct (Nat.eqb_spec k b) as [-> | Hne].
  - rewrite Z.sub_diag. reflexivity.
  - destruct (Z.lt_ge_cases (Z.of_nat k - Z.of_nat b)%Z 0%Z) as [Hneg | Hpos].
    + apply Z.testbit_neg_r. exact Hneg.
    + destruct (Z.of_nat k - Z.of_nat b)%Z eqn:Ed; [lia | | lia].
      reflexivity.
Qed.

Lemma shiftl_1_nonneg : forall b : nat, (0 <= Z.shiftl 1%Z (Z.of_nat b))%Z.
Proof.
  intro b. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.pow_nonneg 2 (Z.of_nat b) ltac:(lia)). lia.
Qed.

Lemma shiftl_1_pos : forall b : nat, (0 < Z.shiftl 1%Z (Z.of_nat b))%Z.
Proof.
  intro b. rewrite Z.shiftl_mul_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 (Z.of_nat b) ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma tma_mask_stride_nonneg : forall step count base,
  (0 <= tma_mask_stride step count base)%Z.
Proof.
  intros step count. induction count as [|n IH]; intro base; cbn.
  - lia.
  - apply Z.lor_nonneg. split; [apply shiftl_1_nonneg | apply IH].
Qed.

Lemma tma_mask_stride_pos : forall step count base,
  1 <= count -> (0 < tma_mask_stride step count base)%Z.
Proof.
  intros step [|n] base Hc; [lia|]. cbn.
  pose proof (tma_mask_stride_nonneg step n (base + step)) as Hnn.
  pose proof (shiftl_1_nonneg base) as Hs.
  assert (Hnz : Z.lor (Z.shiftl 1%Z (Z.of_nat base)) (tma_mask_stride step n (base + step)) <> 0%Z).
  { intro Heq.
    pose proof (f_equal (fun z => Z.testbit z (Z.of_nat base)) Heq) as Htb.
    cbn beta in Htb.
    rewrite Z.lor_spec, shiftl_1_testbit, Nat.eqb_refl, Z.bits_0 in Htb.
    discriminate. }
  assert (Hge : (0 <= Z.lor (Z.shiftl 1%Z (Z.of_nat base)) (tma_mask_stride step n (base + step)))%Z)
    by (apply Z.lor_nonneg; auto).
  lia.
Qed.

Lemma tma_mask_stride_testbit : forall step count base k,
  1 <= step ->
  (Z.testbit (tma_mask_stride step count base) (Z.of_nat k) = true <->
   exists i, i < count /\ k = base + i * step).
Proof.
  intros step count. induction count as [|n IH]; intros base k Hstep; cbn.
  - rewrite Z.bits_0. split; [discriminate | intros [i [Hi _]]; lia].
  - rewrite Z.lor_spec, orb_true_iff, shiftl_1_testbit, Nat.eqb_eq, (IH (base + step) k Hstep).
    split.
    + intros [-> | [i [Hi Hk]]].
      * exists 0. split; lia.
      * exists (S i). split; lia.
    + intros [[|i] [Hi Hk]].
      * left; lia.
      * right; exists i; split; lia.
Qed.

Lemma Z_lt_pow2_of_bits : forall x bound : Z,
  (0 <= x)%Z -> (0 <= bound)%Z ->
  (forall j, (bound <= j)%Z -> Z.testbit x j = false) ->
  (x < 2 ^ bound)%Z.
Proof.
  intros x bound Hx Hb Hbits.
  assert (Hle : (0 <= 2 ^ bound)%Z) by (apply Z.pow_nonneg; lia).
  destruct (Z.lt_ge_cases x (2 ^ bound)) as [Hlt | Hge]; [exact Hlt|].
  assert (Hpos : (0 < x)%Z) by (pose proof (Z.pow_pos_nonneg 2 bound ltac:(lia) Hb); lia).
  pose proof (Z.log2_le_mono (2 ^ bound) x Hge) as Hlog.
  rewrite Z.log2_pow2 in Hlog by exact Hb.
  pose proof (Z.bit_log2 x Hpos) as Htop.
  rewrite Hbits in Htop by exact Hlog. discriminate.
Qed.

Lemma tma_mask_stride_upper : forall step count base bound,
  1 <= step ->
  (count = 0 \/ base + (count - 1) * step < bound) ->
  (tma_mask_stride step count base < Z.shiftl 1%Z (Z.of_nat bound))%Z.
Proof.
  intros step count base bound Hstep Hbd.
  rewrite Z.shiftl_mul_pow2, Z.mul_1_l by lia.
  apply Z_lt_pow2_of_bits; [apply tma_mask_stride_nonneg | lia |].
  intros j Hj.
  destruct (Z.testbit (tma_mask_stride step count base) j) eqn:E; [|reflexivity].
  assert (Hjnn : (0 <= j)%Z) by lia.
  rewrite <- (Z2Nat.id j Hjnn) in E.
  apply tma_mask_stride_testbit in E; [|exact Hstep].
  destruct E as [i [Hi Hk]].
  destruct Hbd as [-> | Hlt]; [lia|].
  assert (Z.to_nat j < bound) by nia. lia.
Qed.

Lemma tma_mask_popcount_zero_above : forall n mask,
  (forall k, k < n -> Z.testbit mask (Z.of_nat k) = false) ->
  tma_mask_popcount n mask = 0.
Proof.
  induction n as [|n IH]; intros mask H; cbn; [reflexivity|].
  rewrite H by lia. cbn. apply IH. intros k Hk. apply H; lia.
Qed.

Lemma tma_mask_popcount_lor_disjoint : forall n m1 m2,
  (forall k, k < n -> Z.testbit m1 (Z.of_nat k) && Z.testbit m2 (Z.of_nat k) = false) ->
  tma_mask_popcount n (Z.lor m1 m2) = tma_mask_popcount n m1 + tma_mask_popcount n m2.
Proof.
  induction n as [|n IH]; intros m1 m2 Hdisj; cbn; [reflexivity|].
  rewrite Z.lor_spec.
  pose proof (Hdisj n ltac:(lia)) as Hn.
  rewrite IH by (intros k Hk; apply Hdisj; lia).
  destruct (Z.testbit m1 (Z.of_nat n)), (Z.testbit m2 (Z.of_nat n)); cbn in *; try discriminate; lia.
Qed.

Lemma tma_mask_popcount_single : forall n b,
  b < n -> tma_mask_popcount n (Z.shiftl 1%Z (Z.of_nat b)) = 1.
Proof.
  induction n as [|n IH]; intros b Hb; [lia|].
  cbn. rewrite shiftl_1_testbit.
  destruct (Nat.eqb_spec n b) as [-> | Hne].
  - rewrite tma_mask_popcount_zero_above; [lia|].
    intros k Hk. rewrite shiftl_1_testbit. apply Nat.eqb_neq. lia.
  - rewrite IH by lia. lia.
Qed.

Lemma tma_mask_stride_popcount : forall step count base n,
  1 <= step ->
  (count = 0 \/ base + (count - 1) * step < n) ->
  tma_mask_popcount n (tma_mask_stride step count base) = count.
Proof.
  intros step count. induction count as [|c IH]; intros base n Hstep Hbd; cbn.
  - apply tma_mask_popcount_zero_above. intros k _. apply Z.bits_0.
  - destruct Hbd as [Habs | Hlt]; [discriminate|].
    rewrite tma_mask_popcount_lor_disjoint.
    + rewrite tma_mask_popcount_single by nia.
      rewrite IH; [lia | exact Hstep | destruct c; [left; reflexivity | right; nia]].
    + intros k Hk. rewrite shiftl_1_testbit.
      destruct (Nat.eqb_spec k base) as [-> | Hne]; [|reflexivity].
      cbn. destruct (Z.testbit (tma_mask_stride step c (base + step)) (Z.of_nat base)) eqn:E; [|reflexivity].
      apply tma_mask_stride_testbit in E; [|exact Hstep].
      destruct E as [i [Hi Hbad]]. nia.
Qed.

(** ** 2. Exact Row & Column Broadcast Coverage on 2D/3D Hopper Clusters *)

Theorem tma_row_multicast_covers_row : forall cx cy y x' y',
  1 <= cx -> y < cy -> x' < cx -> y' < cy ->
  let d := mk_cluster_dims cx cy 1 in
  tma_rank_in_maskb d (tma_row_multicast_mask cx cy y) (linear_cta_rank d x' y' 0) = true <->
  y' = y.
Proof.
  intros cx cy y x' y' Hcx Hy Hx' Hy'.
  set (d := mk_cluster_dims cx cy 1).
  unfold tma_rank_in_maskb, tma_row_multicast_mask.
  rewrite (proj2 (Nat.ltb_lt y cy) Hy).
  assert (Hrk : linear_cta_rank d x' y' 0 < cluster_size d).
  { apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia. }
  rewrite (proj2 (Nat.ltb_lt _ _) Hrk). cbn [andb].
  rewrite tma_mask_stride_testbit by lia.
  unfold linear_cta_rank, d; cbn [cd_x cd_y cd_z].
  split.
  - intros [i [Hi Heq]].
    assert (Heq' : x' + cx * y' = i + cx * y) by lia.
    assert (Hy_eq : (x' + cx * y') / cx = y').
    { rewrite (Nat.mul_comm cx y'), Nat.div_add, Nat.div_small by lia. lia. }
    assert (Hy_eq2 : (i + cx * y) / cx = y).
    { rewrite (Nat.mul_comm cx y), Nat.div_add, Nat.div_small by lia. lia. }
    congruence.
  - intros ->. exists x'. split; lia.
Qed.

Theorem tma_col_multicast_covers_col : forall cx cy x x' y',
  1 <= cy -> x < cx -> x' < cx -> y' < cy ->
  let d := mk_cluster_dims cx cy 1 in
  tma_rank_in_maskb d (tma_col_multicast_mask cx cy x) (linear_cta_rank d x' y' 0) = true <->
  x' = x.
Proof.
  intros cx cy x x' y' Hcy Hx Hx' Hy'.
  set (d := mk_cluster_dims cx cy 1).
  unfold tma_rank_in_maskb, tma_col_multicast_mask.
  rewrite (proj2 (Nat.ltb_lt x cx) Hx).
  assert (Hrk : linear_cta_rank d x' y' 0 < cluster_size d).
  { apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia. }
  rewrite (proj2 (Nat.ltb_lt _ _) Hrk). cbn [andb].
  rewrite tma_mask_stride_testbit by lia.
  unfold linear_cta_rank, d; cbn [cd_x cd_y cd_z].
  split.
  - intros [i [Hi Heq]].
    assert (Hx_eq : (x' + cx * (y' + cy * 0)) mod cx = x').
    { rewrite (Nat.mul_comm cx _), Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    assert (Hx_eq2 : (x + i * cx) mod cx = x).
    { rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    congruence.
  - intros ->. exists y'. split; nia.
Qed.

Theorem tma_row_multicast_mask_valid : forall cx cy x y,
  let d := mk_cluster_dims cx cy 1 in
  valid_hopper_cluster_dims d -> x < cx -> y < cy ->
  tma_multicast_mask_validb d (linear_cta_rank d x y 0) (tma_row_multicast_mask cx cy y) = true.
Proof.
  intros cx cy x y d Hvalid Hx Hy.
  destruct Hvalid as (Hcx & Hcy & Hcz & Hsz).
  unfold d, cluster_size in Hcx, Hcy, Hcz, Hsz; cbn in Hcx, Hcy, Hcz, Hsz.
  unfold tma_multicast_mask_validb, tma_row_multicast_mask.
  rewrite (proj2 (Nat.ltb_lt y cy) Hy).
  repeat rewrite andb_true_iff.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec. unfold valid_hopper_cluster_dims, cluster_size, d; cbn; lia.
  - apply Nat.ltb_lt. apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia.
  - apply Z.ltb_lt. apply tma_mask_stride_pos. lia.
  - apply Z.ltb_lt. apply tma_mask_stride_upper; [lia|].
    right. unfold cluster_size, d; cbn. nia.
  - apply tma_mask_stride_testbit; [lia|].
    exists x. unfold linear_cta_rank, d; cbn. split; lia.
Qed.

Theorem tma_col_multicast_mask_valid : forall cx cy x y,
  let d := mk_cluster_dims cx cy 1 in
  valid_hopper_cluster_dims d -> x < cx -> y < cy ->
  tma_multicast_mask_validb d (linear_cta_rank d x y 0) (tma_col_multicast_mask cx cy x) = true.
Proof.
  intros cx cy x y d Hvalid Hx Hy.
  destruct Hvalid as (Hcx & Hcy & Hcz & Hsz).
  unfold d, cluster_size in Hcx, Hcy, Hcz, Hsz; cbn in Hcx, Hcy, Hcz, Hsz.
  unfold tma_multicast_mask_validb, tma_col_multicast_mask.
  rewrite (proj2 (Nat.ltb_lt x cx) Hx).
  repeat rewrite andb_true_iff.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec. unfold valid_hopper_cluster_dims, cluster_size, d; cbn; lia.
  - apply Nat.ltb_lt. apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia.
  - apply Z.ltb_lt. apply tma_mask_stride_pos. lia.
  - apply Z.ltb_lt. apply tma_mask_stride_upper; [lia|].
    right. unfold cluster_size, d; cbn. nia.
  - apply tma_mask_stride_testbit; [lia|].
    exists y. unfold linear_cta_rank, d; cbn. split; nia.
Qed.

(** ** 3. Pairwise Disjointness Across Distinct Rows / Columns & Unique Intersection *)

Theorem tma_row_multicast_disjoint : forall cx cy y1 y2,
  y1 <> y2 ->
  Z.land (tma_row_multicast_mask cx cy y1) (tma_row_multicast_mask cx cy y2) = 0%Z.
Proof.
  intros cx cy y1 y2 Hne.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  unfold tma_row_multicast_mask.
  destruct (Nat.ltb_spec y1 cy) as [Hy1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec y2 cy) as [Hy2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  destruct (Z.testbit (tma_mask_stride 1 cx (cx * y1)) n) eqn:E1; [|reflexivity].
  destruct (Z.testbit (tma_mask_stride 1 cx (cx * y2)) n) eqn:E2; [|reflexivity].
  rewrite <- (Z2Nat.id n Hn) in E1, E2.
  apply tma_mask_stride_testbit in E1; [|lia].
  apply tma_mask_stride_testbit in E2; [|lia].
  destruct E1 as [i1 [Hi1 Heq1]]. destruct E2 as [i2 [Hi2 Heq2]].
  assert (Hcx : 1 <= cx) by lia.
  assert (Hdiv1 : (cx * y1 + i1 * 1) / cx = y1).
  { replace (cx * y1 + i1 * 1) with (i1 + y1 * cx) by lia.
    rewrite Nat.div_add, Nat.div_small by lia. lia. }
  assert (Hdiv2 : (cx * y2 + i2 * 1) / cx = y2).
  { replace (cx * y2 + i2 * 1) with (i2 + y2 * cx) by lia.
    rewrite Nat.div_add, Nat.div_small by lia. lia. }
  exfalso. apply Hne. congruence.
Qed.

Theorem tma_col_multicast_disjoint : forall cx cy x1 x2,
  x1 <> x2 ->
  Z.land (tma_col_multicast_mask cx cy x1) (tma_col_multicast_mask cx cy x2) = 0%Z.
Proof.
  intros cx cy x1 x2 Hne.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  unfold tma_col_multicast_mask.
  destruct (Nat.ltb_spec x1 cx) as [Hx1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec x2 cx) as [Hx2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  destruct (Z.testbit (tma_mask_stride cx cy x1) n) eqn:E1; [|reflexivity].
  destruct (Z.testbit (tma_mask_stride cx cy x2) n) eqn:E2; [|reflexivity].
  rewrite <- (Z2Nat.id n Hn) in E1, E2.
  assert (Hcx : 1 <= cx) by lia.
  apply tma_mask_stride_testbit in E1; [|exact Hcx].
  apply tma_mask_stride_testbit in E2; [|exact Hcx].
  destruct E1 as [i1 [Hi1 Heq1]]. destruct E2 as [i2 [Hi2 Heq2]].
  assert (Hm1 : (x1 + i1 * cx) mod cx = x1) by (rewrite Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
  assert (Hm2 : (x2 + i2 * cx) mod cx = x2) by (rewrite Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
  exfalso. apply Hne. congruence.
Qed.

Theorem tma_row_col_unique_intersection : forall cx cy x y,
  x < cx -> y < cy ->
  let d := mk_cluster_dims cx cy 1 in
  Z.land (tma_row_multicast_mask cx cy y) (tma_col_multicast_mask cx cy x) =
  Z.shiftl 1%Z (Z.of_nat (linear_cta_rank d x y 0)).
Proof.
  intros cx cy x y Hx Hy d.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec.
  rewrite <- (Z2Nat.id n Hn).
  set (k := Z.to_nat n).
  rewrite shiftl_1_testbit.
  unfold tma_row_multicast_mask, tma_col_multicast_mask.
  rewrite (proj2 (Nat.ltb_lt y cy) Hy), (proj2 (Nat.ltb_lt x cx) Hx).
  destruct (Nat.eqb_spec k (linear_cta_rank d x y 0)) as [-> | Hne].
  - apply andb_true_iff; split.
    + apply tma_mask_stride_testbit; [lia|]. exists x. unfold linear_cta_rank, d; cbn; split; lia.
    + apply tma_mask_stride_testbit; [lia|]. exists y. unfold linear_cta_rank, d; cbn; split; nia.
  - destruct (Z.testbit (tma_mask_stride 1 cx (cx * y)) (Z.of_nat k)) eqn:E1; [|reflexivity].
    destruct (Z.testbit (tma_mask_stride cx cy x) (Z.of_nat k)) eqn:E2; [|reflexivity].
    apply tma_mask_stride_testbit in E1; [|lia].
    apply tma_mask_stride_testbit in E2; [|lia].
    destruct E1 as [ix [Hix Ek1]]. destruct E2 as [iy [Hiy Ek2]].
    assert (Hmod : (cx * y + ix * 1) mod cx = ix).
    { replace (cx * y + ix * 1) with (ix + y * cx) by lia.
      rewrite Nat.Div0.mod_add, Nat.mod_small by lia. reflexivity. }
    assert (Hmod2 : (x + iy * cx) mod cx = x) by (rewrite Nat.Div0.mod_add, Nat.mod_small by lia; reflexivity).
    assert (Hix_eq : ix = x) by congruence.
    exfalso. apply Hne. unfold linear_cta_rank, d; cbn. lia.
Qed.

(** ** 4. Bandwidth Amplification Factor & HBM Savings ([2x2], [4x2], [4x4]) *)

Theorem tma_row_multicast_popcount : forall cx cy y,
  1 <= cx -> y < cy ->
  tma_mask_popcount (cx * cy) (tma_row_multicast_mask cx cy y) = cx.
Proof.
  intros cx cy y Hcx Hy.
  unfold tma_row_multicast_mask. rewrite (proj2 (Nat.ltb_lt y cy) Hy).
  apply tma_mask_stride_popcount; [lia | right; nia].
Qed.

Theorem tma_col_multicast_popcount : forall cx cy x,
  1 <= cy -> x < cx ->
  tma_mask_popcount (cx * cy) (tma_col_multicast_mask cx cy x) = cy.
Proof.
  intros cx cy x Hcy Hx.
  unfold tma_col_multicast_mask. rewrite (proj2 (Nat.ltb_lt x cx) Hx).
  apply tma_mask_stride_popcount; [lia | right; nia].
Qed.

(** One HBM TMA fetch of [box_bytes] delivers [cx * box_bytes] total SMEM bytes
    across row [y] (saving [(cx - 1) * box_bytes], i.e., [1 - 1/cx] HBM traffic),
    and [cy * box_bytes] across col [x] (saving [(cy - 1) * box_bytes], i.e.,
    [1 - 1/cy] HBM traffic). *)
Theorem tma_2d_multicast_bw_amplification : forall cx cy x y box_bytes,
  1 <= cx -> 1 <= cy -> x < cx -> y < cy ->
  let row_ctas := tma_mask_popcount (cx * cy) (tma_row_multicast_mask cx cy y) in
  let col_ctas := tma_mask_popcount (cx * cy) (tma_col_multicast_mask cx cy x) in
  row_ctas = cx /\ col_ctas = cy /\
  row_ctas * box_bytes = box_bytes + (cx - 1) * box_bytes /\
  col_ctas * box_bytes = box_bytes + (cy - 1) * box_bytes.
Proof.
  intros cx cy x y box_bytes Hcx Hcy Hx Hy.
  rewrite tma_row_multicast_popcount by lia.
  rewrite tma_col_multicast_popcount by lia.
  repeat split; nia.
Qed.

(** Concrete mask, validity, and amplification checks for [2x2], [4x2], and [4x4] clusters. *)
Theorem tma_multicast_2x2_4x2_4x4_summary :
  (* 2x2: 4 CTAs, 2x A-row and 2x B-col amplification (50% / 50% HBM saved) *)
  tma_row_multicast_mask 2 2 0 = 3%Z /\
  tma_row_multicast_mask 2 2 1 = 12%Z /\
  tma_col_multicast_mask 2 2 0 = 5%Z /\
  tma_col_multicast_mask 2 2 1 = 10%Z /\
  tma_mask_popcount 4 (tma_row_multicast_mask 2 2 0) = 2 /\
  tma_mask_popcount 4 (tma_col_multicast_mask 2 2 0) = 2 /\
  (* 4x2: 8 CTAs, 4x A-row (75% saved) and 2x B-col (50% saved) *)
  tma_row_multicast_mask 4 2 0 = 15%Z /\
  tma_row_multicast_mask 4 2 1 = 240%Z /\
  tma_col_multicast_mask 4 2 0 = 17%Z /\
  tma_col_multicast_mask 4 2 3 = 136%Z /\
  tma_mask_popcount 8 (tma_row_multicast_mask 4 2 0) = 4 /\
  tma_mask_popcount 8 (tma_col_multicast_mask 4 2 0) = 2 /\
  (* 4x4: 16 CTAs, 4x A-row (75% saved) and 4x B-col (75% saved) *)
  tma_row_multicast_mask 4 4 0 = 15%Z /\
  tma_row_multicast_mask 4 4 3 = 61440%Z /\
  tma_col_multicast_mask 4 4 0 = 4369%Z /\
  tma_col_multicast_mask 4 4 3 = 34952%Z /\
  tma_mask_popcount 16 (tma_row_multicast_mask 4 4 0) = 4 /\
  tma_mask_popcount 16 (tma_col_multicast_mask 4 4 0) = 4.
Proof. repeat split; vm_compute; reflexivity. Qed.

(** ** 5. Conditional Hardware Delivery Corollary for 2D Row/Col Multicast *)

Theorem tma_row_multicast_delivers_row : forall device c cx cy y tx after,
  h100_tma_cluster_multicast_conformance device ->
  tcm_dims c = mk_cluster_dims cx cy 1 ->
  tcm_mask c = tma_row_multicast_mask cx cy y ->
  1 <= cx -> y < cy ->
  tma_cluster_multicast_call_validb c = true ->
  device c tx after ->
  forall x' y', x' < cx -> y' < cy ->
    let k := linear_cta_rank (mk_cluster_dims cx cy 1) x' y' 0 in
    if y' =? y then
      tx k = tcm_tx_bytes c /\
      forall off, (0 <= off < tcm_tx_bytes c)%Z ->
        after k (tcm_dst c + off)%Z = tcm_payload c off
    else
      tx k = 0%Z /\ forall a, after k a = tcm_before c k a.
Proof.
  intros device c cx cy y tx after (Hcomp & Hplace & Hframe) Hdims Hmask Hcx Hy Hval Hdev x' y' Hx' Hy'.
  set (d := mk_cluster_dims cx cy 1).
  set (k := linear_cta_rank d x' y' 0).
  pose proof (tma_row_multicast_covers_row cx cy y x' y' Hcx Hy Hx' Hy') as Hcov.
  fold d k in Hcov.
  destruct (Nat.eqb_spec y' y) as [Hy_eq | Hy_ne].
  - assert (Hin : tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k = true)
      by (rewrite Hdims, Hmask; apply Hcov; exact Hy_eq).
    split.
    + rewrite (Hcomp c tx after Hval Hdev k), Hin. reflexivity.
    + intros off Hoff. exact (Hplace c tx after Hval Hdev k Hin off Hoff).
  - assert (Hout : tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k = false).
    { destruct (tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k) eqn:E; [|reflexivity].
      rewrite Hdims, Hmask in E. apply Hcov in E. contradiction. }
    split.
    + rewrite (Hcomp c tx after Hval Hdev k), Hout. reflexivity.
    + intro a. apply (Hframe c tx after Hval Hdev k a). rewrite Hout. reflexivity.
Qed.

Theorem tma_col_multicast_delivers_col : forall device c cx cy x tx after,
  h100_tma_cluster_multicast_conformance device ->
  tcm_dims c = mk_cluster_dims cx cy 1 ->
  tcm_mask c = tma_col_multicast_mask cx cy x ->
  1 <= cy -> x < cx ->
  tma_cluster_multicast_call_validb c = true ->
  device c tx after ->
  forall x' y', x' < cx -> y' < cy ->
    let k := linear_cta_rank (mk_cluster_dims cx cy 1) x' y' 0 in
    if x' =? x then
      tx k = tcm_tx_bytes c /\
      forall off, (0 <= off < tcm_tx_bytes c)%Z ->
        after k (tcm_dst c + off)%Z = tcm_payload c off
    else
      tx k = 0%Z /\ forall a, after k a = tcm_before c k a.
Proof.
  intros device c cx cy x tx after (Hcomp & Hplace & Hframe) Hdims Hmask Hcy Hx Hval Hdev x' y' Hx' Hy'.
  set (d := mk_cluster_dims cx cy 1).
  set (k := linear_cta_rank d x' y' 0).
  pose proof (tma_col_multicast_covers_col cx cy x x' y' Hcy Hx Hx' Hy') as Hcov.
  fold d k in Hcov.
  destruct (Nat.eqb_spec x' x) as [Hx_eq | Hx_ne].
  - assert (Hin : tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k = true)
      by (rewrite Hdims, Hmask; apply Hcov; exact Hx_eq).
    split.
    + rewrite (Hcomp c tx after Hval Hdev k), Hin. reflexivity.
    + intros off Hoff. exact (Hplace c tx after Hval Hdev k Hin off Hoff).
  - assert (Hout : tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k = false).
    { destruct (tma_rank_in_maskb (tcm_dims c) (tcm_mask c) k) eqn:E; [|reflexivity].
      rewrite Hdims, Hmask in E. apply Hcov in E. contradiction. }
    split.
    + rewrite (Hcomp c tx after Hval Hdev k), Hout. reflexivity.
    + intro a. apply (Hframe c tx after Hval Hdev k a). rewrite Hout. reflexivity.
Qed.

(** ** 6. Full 3D Cluster Multicast Coverage, Validity, Disjointness, Intersection & Popcount *)

Theorem tma_row_multicast_3d_covers_row : forall d y z x' y' z',
  valid_hopper_cluster_dims d ->
  y < cd_y d -> z < cd_z d ->
  cta_coords_valid d x' y' z' ->
  tma_rank_in_maskb d (tma_row_multicast_mask_3d d y z) (linear_cta_rank d x' y' z') = true <->
  y' = y /\ z' = z.
Proof.
  intros [cx cy cz] y z x' y' z' (Hcx & Hcy & Hcz & Hsz) Hy Hz (Hx' & Hy' & Hz').
  cbn in Hcx, Hcy, Hcz, Hsz, Hy, Hz, Hx', Hy', Hz'.
  unfold tma_rank_in_maskb, tma_row_multicast_mask_3d.
  cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt y cy) Hy), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  assert (Hrk : linear_cta_rank d x' y' z' < cluster_size d).
  { apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia. }
  rewrite (proj2 (Nat.ltb_lt _ _) Hrk). cbn [andb].
  rewrite tma_mask_stride_testbit by lia.
  split.
  - intros [i [Hi Heq]].
    assert (Hlin : linear_cta_rank d x' y' z' = linear_cta_rank d i y z).
    { unfold linear_cta_rank, d in *; cbn in *. lia. }
    apply linear_cta_rank_injective in Hlin;
      [destruct Hlin as [_ [-> ->]]; auto | unfold cta_coords_valid, d; cbn; lia | unfold cta_coords_valid, d; cbn; lia].
  - intros [-> ->]. exists x'. unfold linear_cta_rank, d; cbn. split; lia.
Qed.

Theorem tma_col_multicast_3d_covers_col : forall d x z x' y' z',
  valid_hopper_cluster_dims d ->
  x < cd_x d -> z < cd_z d ->
  cta_coords_valid d x' y' z' ->
  tma_rank_in_maskb d (tma_col_multicast_mask_3d d x z) (linear_cta_rank d x' y' z') = true <->
  x' = x /\ z' = z.
Proof.
  intros [cx cy cz] x z x' y' z' (Hcx & Hcy & Hcz & Hsz) Hx Hz (Hx' & Hy' & Hz').
  cbn in Hcx, Hcy, Hcz, Hsz, Hx, Hz, Hx', Hy', Hz'.
  unfold tma_rank_in_maskb, tma_col_multicast_mask_3d.
  cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt x cx) Hx), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  assert (Hrk : linear_cta_rank d x' y' z' < cluster_size d).
  { apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia. }
  rewrite (proj2 (Nat.ltb_lt _ _) Hrk). cbn [andb].
  rewrite tma_mask_stride_testbit by lia.
  split.
  - intros [i [Hi Heq]].
    assert (Hlin : linear_cta_rank d x' y' z' = linear_cta_rank d x i z).
    { unfold linear_cta_rank, d in *; cbn in *. nia. }
    apply linear_cta_rank_injective in Hlin;
      [destruct Hlin as [-> [_ ->]]; auto | unfold cta_coords_valid, d; cbn; lia | unfold cta_coords_valid, d; cbn; lia].
  - intros [-> ->]. exists y'. unfold linear_cta_rank, d; cbn. split; nia.
Qed.

Theorem tma_row_multicast_3d_mask_valid : forall d x y z,
  valid_hopper_cluster_dims d -> cta_coords_valid d x y z ->
  tma_multicast_mask_validb d (linear_cta_rank d x y z) (tma_row_multicast_mask_3d d y z) = true.
Proof.
  intros [cx cy cz] x y z Hvalid (Hx & Hy & Hz).
  destruct Hvalid as (Hcx & Hcy & Hcz & Hsz).
  cbn in Hcx, Hcy, Hcz, Hsz, Hx, Hy, Hz.
  unfold tma_multicast_mask_validb, tma_row_multicast_mask_3d.
  cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt y cy) Hy), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  repeat rewrite andb_true_iff.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec. unfold valid_hopper_cluster_dims, d; cbn; auto.
  - apply Nat.ltb_lt. apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia.
  - apply Z.ltb_lt. apply tma_mask_stride_pos. lia.
  - apply Z.ltb_lt. apply tma_mask_stride_upper; [lia|].
    right.
    pose proof (linear_cta_rank_bound d (cx - 1) y z ltac:(unfold cta_coords_valid, d; cbn; lia)) as Hbd.
    unfold valid_cta_rank, linear_cta_rank, d in *; cbn in *. lia.
  - apply tma_mask_stride_testbit; [lia|].
    exists x. unfold linear_cta_rank, d; cbn. split; lia.
Qed.

Theorem tma_col_multicast_3d_mask_valid : forall d x y z,
  valid_hopper_cluster_dims d -> cta_coords_valid d x y z ->
  tma_multicast_mask_validb d (linear_cta_rank d x y z) (tma_col_multicast_mask_3d d x z) = true.
Proof.
  intros [cx cy cz] x y z Hvalid (Hx & Hy & Hz).
  destruct Hvalid as (Hcx & Hcy & Hcz & Hsz).
  cbn in Hcx, Hcy, Hcz, Hsz, Hx, Hy, Hz.
  unfold tma_multicast_mask_validb, tma_col_multicast_mask_3d.
  cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt x cx) Hx), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  repeat rewrite andb_true_iff.
  repeat split.
  - apply valid_hopper_cluster_dimsb_spec. unfold valid_hopper_cluster_dims, d; cbn; auto.
  - apply Nat.ltb_lt. apply linear_cta_rank_bound. unfold cta_coords_valid, d; cbn; lia.
  - apply Z.ltb_lt. apply tma_mask_stride_pos. lia.
  - apply Z.ltb_lt. apply tma_mask_stride_upper; [lia|].
    right.
    pose proof (linear_cta_rank_bound d x (cy - 1) z ltac:(unfold cta_coords_valid, d; cbn; lia)) as Hbd.
    unfold valid_cta_rank, linear_cta_rank, d in *; cbn in *. nia.
  - apply tma_mask_stride_testbit; [lia|].
    exists y. unfold linear_cta_rank, d; cbn. split; nia.
Qed.

Theorem tma_row_multicast_3d_disjoint : forall d y1 z1 y2 z2,
  valid_hopper_cluster_dims d ->
  (y1 <> y2 \/ z1 <> z2) ->
  Z.land (tma_row_multicast_mask_3d d y1 z1) (tma_row_multicast_mask_3d d y2 z2) = 0%Z.
Proof.
  intros [cx cy cz] y1 z1 y2 z2 (Hcx & Hcy & Hcz & Hsz) Hne.
  cbn in Hcx, Hcy, Hcz, Hsz.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  unfold tma_row_multicast_mask_3d; cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  destruct (Nat.ltb_spec y1 cy) as [Hy1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec z1 cz) as [Hz1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec y2 cy) as [Hy2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  destruct (Nat.ltb_spec z2 cz) as [Hz2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  cbn [andb].
  destruct (Z.testbit (tma_mask_stride 1 cx (linear_cta_rank d 0 y1 z1)) n) eqn:E1; [|reflexivity].
  destruct (Z.testbit (tma_mask_stride 1 cx (linear_cta_rank d 0 y2 z2)) n) eqn:E2; [|reflexivity].
  rewrite <- (Z2Nat.id n Hn) in E1, E2.
  apply tma_mask_stride_testbit in E1; [|lia].
  apply tma_mask_stride_testbit in E2; [|lia].
  destruct E1 as [i1 [Hi1 Heq1]]. destruct E2 as [i2 [Hi2 Heq2]].
  assert (Hlin : linear_cta_rank d i1 y1 z1 = linear_cta_rank d i2 y2 z2).
  { unfold linear_cta_rank, d in *; cbn in *. lia. }
  apply linear_cta_rank_injective in Hlin;
    [destruct Hlin as [_ [? ?]]; destruct Hne; contradiction
    | unfold cta_coords_valid, d; cbn; lia
    | unfold cta_coords_valid, d; cbn; lia].
Qed.

Theorem tma_col_multicast_3d_disjoint : forall d x1 z1 x2 z2,
  valid_hopper_cluster_dims d ->
  (x1 <> x2 \/ z1 <> z2) ->
  Z.land (tma_col_multicast_mask_3d d x1 z1) (tma_col_multicast_mask_3d d x2 z2) = 0%Z.
Proof.
  intros [cx cy cz] x1 z1 x2 z2 (Hcx & Hcy & Hcz & Hsz) Hne.
  cbn in Hcx, Hcy, Hcz, Hsz.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec, Z.bits_0.
  unfold tma_col_multicast_mask_3d; cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  destruct (Nat.ltb_spec x1 cx) as [Hx1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec z1 cz) as [Hz1 | _]; [|rewrite Z.bits_0; reflexivity].
  destruct (Nat.ltb_spec x2 cx) as [Hx2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  destruct (Nat.ltb_spec z2 cz) as [Hz2 | _]; [|rewrite Z.bits_0, andb_false_r; reflexivity].
  cbn [andb].
  destruct (Z.testbit (tma_mask_stride cx cy (linear_cta_rank d x1 0 z1)) n) eqn:E1; [|reflexivity].
  destruct (Z.testbit (tma_mask_stride cx cy (linear_cta_rank d x2 0 z2)) n) eqn:E2; [|reflexivity].
  rewrite <- (Z2Nat.id n Hn) in E1, E2.
  apply tma_mask_stride_testbit in E1; [|lia].
  apply tma_mask_stride_testbit in E2; [|lia].
  destruct E1 as [i1 [Hi1 Heq1]]. destruct E2 as [i2 [Hi2 Heq2]].
  assert (Hlin : linear_cta_rank d x1 i1 z1 = linear_cta_rank d x2 i2 z2).
  { unfold linear_cta_rank, d in *; cbn in *. nia. }
  apply linear_cta_rank_injective in Hlin;
    [destruct Hlin as [? [_ ?]]; destruct Hne; contradiction
    | unfold cta_coords_valid, d; cbn; lia
    | unfold cta_coords_valid, d; cbn; lia].
Qed.

Theorem tma_row_col_3d_unique_intersection : forall d x y z,
  valid_hopper_cluster_dims d -> cta_coords_valid d x y z ->
  Z.land (tma_row_multicast_mask_3d d y z) (tma_col_multicast_mask_3d d x z) =
  Z.shiftl 1%Z (Z.of_nat (linear_cta_rank d x y z)).
Proof.
  intros [cx cy cz] x y z (Hcx & Hcy & Hcz & Hsz) (Hx & Hy & Hz).
  cbn in Hcx, Hcy, Hcz, Hsz, Hx, Hy, Hz.
  apply Z.bits_inj'. intros n Hn.
  rewrite Z.land_spec.
  rewrite <- (Z2Nat.id n Hn).
  set (k := Z.to_nat n).
  rewrite shiftl_1_testbit.
  unfold tma_row_multicast_mask_3d, tma_col_multicast_mask_3d; cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt x cx) Hx), (proj2 (Nat.ltb_lt y cy) Hy), (proj2 (Nat.ltb_lt z cz) Hz).
  cbn [andb].
  destruct (Nat.eqb_spec k (linear_cta_rank d x y z)) as [-> | Hne].
  - apply andb_true_iff; split.
    + apply tma_mask_stride_testbit; [lia|]. exists x. unfold linear_cta_rank, d; cbn; split; lia.
    + apply tma_mask_stride_testbit; [lia|]. exists y. unfold linear_cta_rank, d; cbn; split; nia.
  - destruct (Z.testbit (tma_mask_stride 1 cx (linear_cta_rank d 0 y z)) (Z.of_nat k)) eqn:E1; [|reflexivity].
    destruct (Z.testbit (tma_mask_stride cx cy (linear_cta_rank d x 0 z)) (Z.of_nat k)) eqn:E2; [|reflexivity].
    apply tma_mask_stride_testbit in E1; [|lia].
    apply tma_mask_stride_testbit in E2; [|lia].
    destruct E1 as [ix [Hix Ek1]]. destruct E2 as [iy [Hiy Ek2]].
    assert (Hlin : linear_cta_rank d ix y z = linear_cta_rank d x iy z).
    { unfold linear_cta_rank, d in *; cbn in *. nia. }
    apply linear_cta_rank_injective in Hlin;
      [destruct Hlin as [-> [-> _]]; exfalso; apply Hne; unfold linear_cta_rank, d in *; cbn in *; lia
      | unfold cta_coords_valid, d; cbn; lia
      | unfold cta_coords_valid, d; cbn; lia].
Qed.

Theorem tma_row_multicast_3d_popcount : forall d y z,
  valid_hopper_cluster_dims d -> y < cd_y d -> z < cd_z d ->
  tma_mask_popcount (cluster_size d) (tma_row_multicast_mask_3d d y z) = cd_x d.
Proof.
  intros [cx cy cz] y z (Hcx & Hcy & Hcz & Hsz) Hy Hz.
  cbn in Hcx, Hcy, Hcz, Hsz, Hy, Hz.
  unfold tma_row_multicast_mask_3d; cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt y cy) Hy), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  apply tma_mask_stride_popcount; [lia|]. right.
  pose proof (linear_cta_rank_bound d (cx - 1) y z ltac:(unfold cta_coords_valid, d; cbn; lia)) as Hbd.
  unfold valid_cta_rank, linear_cta_rank, d in *; cbn in *. lia.
Qed.

Theorem tma_col_multicast_3d_popcount : forall d x z,
  valid_hopper_cluster_dims d -> x < cd_x d -> z < cd_z d ->
  tma_mask_popcount (cluster_size d) (tma_col_multicast_mask_3d d x z) = cd_y d.
Proof.
  intros [cx cy cz] x z (Hcx & Hcy & Hcz & Hsz) Hx Hz.
  cbn in Hcx, Hcy, Hcz, Hsz, Hx, Hz.
  unfold tma_col_multicast_mask_3d; cbn [cd_x cd_y cd_z].
  set (d := mk_cluster_dims cx cy cz).
  rewrite (proj2 (Nat.ltb_lt x cx) Hx), (proj2 (Nat.ltb_lt z cz) Hz). cbn [andb].
  apply tma_mask_stride_popcount; [lia|]. right.
  pose proof (linear_cta_rank_bound d x (cy - 1) z ltac:(unfold cta_coords_valid, d; cbn; lia)) as Hbd.
  unfold valid_cta_rank, linear_cta_rank, d in *; cbn in *. nia.
Qed.

(** ** 7. 2-CTA Backward Compatibility ([2 x 1 x 1], mask [0b11 = 3]) *)

Theorem tma_multicast_2cta_special_case :
  let d2 := mk_cluster_dims 2 1 1 in
  cluster_size d2 = mc_cluster /\
  tma_row_multicast_mask 2 1 0 = 3%Z /\
  tma_multicast_mask_validb d2 0 (tma_row_multicast_mask 2 1 0) = true /\
  tma_multicast_mask_validb d2 1 (tma_row_multicast_mask 2 1 0) = true /\
  tma_mask_popcount (cluster_size d2) (tma_row_multicast_mask 2 1 0) = 2 /\
  (forall l k, mc_mask l = 3%Z ->
     tma_rank_in_maskb d2 (tma_row_multicast_mask 2 1 0) k = mc_inb l k).
Proof.
  cbn. repeat split; try reflexivity.
  intros l k Hl. unfold tma_rank_in_maskb, mc_inb, mc_cluster, cluster_size.
  cbn. rewrite Hl. reflexivity.
Qed.
