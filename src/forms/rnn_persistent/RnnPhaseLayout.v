(** * Layout arithmetic of the persistent RNN phase launch (milestone 8, LSTM)

    Closed-form facts about the positions a thread of block [blk] (direction [d = blk / (H/U)], units
    [j0 .. j0+U-1], [j0 = (blk mod (H/U)) * U]) and lane [tid] accesses, for a launch with [dirs <= 2]
    directions and the strides of M10's [RnnStep] ([gx_b = dirs*4H], [gx_t = B*gx_b], [out_b = dirs*H],
    [out_t = B*out_b]):

    - every position is a mixed-radix number: [hs] words [hsi = hb*SP + c*P + (4w + l)] (the h word of
      batch row [hb], column [(hb, c, w)]-th quad, lane [l]), dot reads [s_hpos b k = (b0+b)*SP + q*P + k],
      [part] words [pidx = (lr*B + b0+b)*S + q], out / cn words [((t*B + b)*dirs + d)*H + j] and [(d*B + b)*H + j];
    - so they are injective in the owner ([mix_inj]): [hsi_owner], [pidx_owner], [cidx_owner], [out_owner];
    - every [hs] word a dot thread reads was written by a lane of its block ([hs_cover]), every [part] word below
      [4UBS] is written by a dot lane ([part_cover_geometry]);
    - ranges: every access lies inside its view ([range_*]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Arith.Arith Lia.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnPrologue4 RnnSeg1.
Import ListNotations.
Open Scope Z_scope.

Lemma mix_inj : forall m a a' x x', 0 <= x < m -> 0 <= x' < m -> a * m + x = a' * m + x' -> a = a' /\ x = x'.
Proof.
  intros m a a' x x' X X' E.
  destruct (Z.lt_trichotomy a a') as [Lt|[Eq|Gt]]; [nia|subst; lia|nia].
Qed.

Lemma mix_lt : forall A m a x, 0 <= a < A -> 0 <= x < m -> 0 <= a * m + x < A * m.
Proof. intros; nia. Qed.

Section Layout.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Local Notation NG := (z (r_gates dims)).
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation BS := (z (rd_groups dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation KS := (z (r_ks dims)).
Local Notation P := (z (r_pitch dims)).
Local Notation SP := (z (r_slab dims)).
Local Notation BR := (z (r_br dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation KS4 := (z (r_ks dims / 4)).
Local Notation D := (z dirs).

(** ** Dimension identities *)
Lemma ks_four : KS = 4 * KS4.
Proof.
  pose proof (dk_ks_div _ Ok); pose proof (Nat.div_mod_eq (r_ks dims) 4); unfold z; lia.
Qed.
Lemma hidden_slices' : H = SL * KS.
Proof. exact (hidden_slices dims Ok). Qed.
Lemma hidden_units' : H = HU * U.
Proof. exact (hidden_units dims Ok). Qed.
Lemma batch_groups : B = BS * BR.
Proof.
  pose proof (dk_groups_div _ Ok); pose proof (Nat.div_mod_eq (rd_batch dims) (rd_groups dims)).
  assert (E : rd_batch dims = (rd_groups dims * r_br dims)%nat) by (unfold r_br; lia).
  unfold z; rewrite E at 1; apply Nat2Z.inj_mul.
Qed.
Lemma pitch_ks : P = KS + 4.
Proof. unfold r_pitch, z; lia. Qed.
Lemma slab_sp : SP = SL * P.
Proof. unfold r_slab, z; lia. Qed.
Lemma nat_hidden : rd_hidden dims = (rd_slices dims * (4 * (r_ks dims / 4)))%nat.
Proof.
  pose proof (dk_slices_div _ Ok); pose proof (Nat.div_mod_eq (rd_hidden dims) (rd_slices dims)).
  pose proof (dk_ks_div _ Ok); pose proof (Nat.div_mod_eq (r_ks dims) 4).
  assert (A : rd_hidden dims = (rd_slices dims * r_ks dims)%nat) by (unfold r_ks; lia).
  rewrite A; f_equal; lia.
Qed.
Lemma h4_eq : z (rd_hidden dims / 4) = SL * KS4.
Proof.
  rewrite nat_hidden; replace (rd_slices dims * (4 * (r_ks dims / 4)))%nat with (rd_slices dims * (r_ks dims / 4) * 4)%nat by ring.
  rewrite Nat.div_mul by lia; unfold z; apply Nat2Z.inj_mul.
Qed.
Lemma vec_eq : z (r_vec dims) = B * (SL * KS4).
Proof.
  unfold r_vec; rewrite nat_hidden.
  replace (rd_batch dims * (rd_slices dims * (4 * (r_ks dims / 4))))%nat with (rd_batch dims * (rd_slices dims * (r_ks dims / 4)) * 4)%nat by ring.
  rewrite Nat.div_mul by lia; unfold z; rewrite !Nat2Z.inj_mul; reflexivity.
Qed.
Lemma gus_eq_geometry : z (r_gates dims * rd_units dims * rd_slices dims) = NG * U * SL.
Proof. unfold z; rewrite !Nat2Z.inj_mul; reflexivity. Qed.

Section Thread1.
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < NT.
Hypothesis Blk : 0 <= blk < D * HU.
Let Blk2 : 0 <= blk < 2 * HU.
Proof. exact (blk_two dims _ dirs Blk Dirs). Qed.
Ltac caps := assert (NgRange: 3<=NG<=4) by (unfold r_gates;destruct (rd_lstm dims);[change (3<=4<=4)|change (3<=3<=4)];lia); pose proof (c_hidden dims Ok tid blk Tid Blk2); pose proof (c_batch dims Ok tid blk Tid Blk2);
  pose proof (c_threads dims Ok tid blk Tid Blk2); pose proof (c_units dims Ok tid blk Tid Blk2);
  pose proof (c_slices dims Ok tid blk Tid Blk2); pose proof (c_groups dims Ok tid blk Tid Blk2);
  pose proof (c_ks dims Ok tid blk Tid Blk2); pose proof (c_hu dims Ok tid blk Tid Blk2); pose proof (c_br dims Ok tid blk Tid Blk2).

Lemma blk_split : blk = v_d dims blk * HU + v_jb dims blk /\ 0 <= v_d dims blk < D /\ 0 <= v_jb dims blk < HU.
Proof.
  caps; unfold v_d, v_jb; pose proof (Z.div_mod blk HU ltac:(lia)); pose proof (Z.mod_pos_bound blk HU ltac:(lia)).
  split; [lia|split; [|lia]]; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia].
Qed.

(** ** Dot lanes *)
Lemma dot_split_geometry : v_dot dims tid = true ->
  tid = (v_tdg dims tid * (NG * U) + v_lr dims tid) * SL + v_q dims tid /\
  0 <= v_tdg dims tid < BS /\ 0 <= v_lr dims tid < NG * U /\ 0 <= v_q dims tid < SL.
Proof.
  intros Dot; caps; unfold v_dot in Dot; apply Z.ltb_lt in Dot.
  assert (GUSBS : z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims) = NG * U * SL * BS)
    by (rewrite Nat2Z.inj_mul; fold z; rewrite gus_eq_geometry; reflexivity).
  rewrite GUSBS in Dot.
  unfold v_tdg, v_lr, v_q, v_tmg; rewrite gus_eq_geometry.
  pose proof (Z.div_mod tid (NG * U * SL) ltac:(nia)) as E1; pose proof (Z.mod_pos_bound tid (NG * U * SL) ltac:(nia)) as M1.
  set (m := tid mod (NG * U * SL)) in *.
  pose proof (Z.div_mod m SL ltac:(lia)) as E2; pose proof (Z.mod_pos_bound m SL ltac:(lia)) as M2.
  assert (Q : tid mod SL = m mod SL).
  { unfold m; rewrite Z.mod_mod_divide; [reflexivity|exists (NG * U); ring]. }
  rewrite Q; split; [|split; [|split]].
  - rewrite E1 at 1; rewrite E2 at 1; ring.
  - split; [apply Z.div_pos; nia|apply Z.div_lt_upper_bound; nia].
  - split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia].
  - exact M2.
Qed.
Lemma b0_eq : v_b0 dims tid = v_tdg dims tid * BR.
Proof. reflexivity. Qed.
Lemma hpos_eq : forall b k, s_hpos dims tid b k = (v_b0 dims tid + z b) * SP + v_q dims tid * P + z k.
Proof. intros; unfold s_hpos, v_hbase, v_hb1, v_b0b, v_qp; ring. Qed.
Lemma pidx_eq : forall b, v_pidx dims tid b = (v_lr dims tid * B + (v_b0 dims tid + z b)) * SL + v_q dims tid.
Proof. intros; unfold v_pidx, v_pl3, v_pl2, v_lrb, v_b0b; ring. Qed.

(** ** Transfer lanes: the [hs] word of round [r], lane [l] *)
Lemma hsi_split : forall r l, v_ok dims tid r = true -> (l < 4)%nat -> exists hb c w,
  v_hsi dims tid r l = hb * SP + (c * P + (4 * w + z l)) /\ v_e dims tid r = (hb * SL + c) * KS4 + w /\
  0 <= hb < B /\ 0 <= c < SL /\ 0 <= w < KS4.
Proof.
  intros r l Okr Hl; caps; pose proof ks_four as KSF; pose proof h4_eq as H4E; pose proof vec_eq as VE; pose proof pitch_ks as PK;
  pose proof slab_sp as SPE.
  unfold v_ok in Okr; apply Z.ltb_lt in Okr.
  assert (Pe : 0 <= v_e dims tid r) by (unfold v_e, z; lia).
  assert (K4 : 0 < KS4) by lia.
  set (e := v_e dims tid r) in *.
  exists (e / (SL * KS4)), ((e mod (SL * KS4)) / KS4), ((e mod (SL * KS4)) mod KS4).
  pose proof (Z.div_mod e (SL * KS4) ltac:(nia)) as E1; pose proof (Z.mod_pos_bound e (SL * KS4) ltac:(nia)) as M1.
  set (hm := e mod (SL * KS4)) in *.
  pose proof (Z.div_mod hm KS4 ltac:(lia)) as E2; pose proof (Z.mod_pos_bound hm KS4 ltac:(lia)) as M2.
  set (c := hm / KS4) in *; set (w := hm mod KS4) in *.
  assert (C : 0 <= c < SL) by (unfold c; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]).
  assert (Hb : 0 <= e / (SL * KS4) < B) by (split; [apply Z.div_pos; nia|apply Z.div_lt_upper_bound; nia]).
  assert (Hk : v_hk dims tid r = c * KS + 4 * w).
  { unfold v_hk, v_hm; fold e; rewrite H4E; fold hm; rewrite E2 at 1; rewrite KSF; lia. }
  assert (Q : v_hk dims tid r / KS = c /\ v_hk dims tid r mod KS = 4 * w).
  { rewrite Hk; split; [symmetry; apply Z.div_unique with (4 * w); lia|symmetry; apply Z.mod_unique with c; lia]. }
  split; [|split; [rewrite E1 at 1; rewrite E2 at 1; ring|split; [exact Hb|split; [exact C|exact M2]]]].
  unfold v_hsi, v_hsbase, v_hs1, v_hkm, v_hkp, v_hkks, v_hsb, v_hb; fold e; rewrite H4E; destruct Q as [Q1 Q2]; rewrite Q1, Q2; ring.
Qed.

Lemma round_cover : forall e, 0 <= e < z (r_vec dims) -> exists tid' r, 0 <= tid' < NT /\ (r < r_rounds dims)%nat /\
  v_e dims tid' r = e /\ v_ok dims tid' r = true.
Proof.
  intros e Range; caps.
  assert (Pnt : 0 < NT) by (pose proof (dk_dot_threads _ Ok); pose proof (dk_units _ Ok); pose proof (dk_slices _ Ok);
    pose proof (dk_groups _ Ok); unfold z in *; lia).
  exists (e mod NT), (Z.to_nat (e / NT)).
  pose proof (Z.div_mod e NT ltac:(lia)); pose proof (Z.mod_pos_bound e NT ltac:(lia)).
  assert (Q : 0 <= e / NT) by (apply Z.div_pos; lia).
  assert (Ve : v_e dims (e mod NT) (Z.to_nat (e / NT)) = e) by (unfold v_e; unfold z in *; rewrite Nat2Z.inj_mul, Z2Nat.id by lia; lia).
  split; [lia|split; [|split; [exact Ve|unfold v_ok; rewrite Ve; apply Z.ltb_lt; lia]]].
  unfold r_rounds; apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia.
  rewrite Nat2Z.inj_div, Nat2Z.inj_sub, Nat2Z.inj_add by (unfold z in *; lia); fold z.
  set (V := z (r_vec dims)) in *.
  assert (Le : e / NT <= (V - 1) / NT) by (apply Z.div_le_mono; lia).
  change (z 1) with 1; replace (V + NT - 1) with ((V - 1) + 1 * NT) by ring.
  rewrite Z.div_add by lia; lia.
Qed.

End Thread1.

Section Owner.
Variable blk : Z.
Hypothesis Blk : 0 <= blk < D * HU.

(** ** Ownership: the hs word of a transfer lane *)
Lemma hsi_owner : forall tid1 tid2 r1 r2 l1 l2, 0 <= tid1 < NT -> 0 <= tid2 < NT ->
  v_ok dims tid1 r1 = true -> v_ok dims tid2 r2 = true -> (l1 < 4)%nat -> (l2 < 4)%nat ->
  v_hsi dims tid1 r1 l1 = v_hsi dims tid2 r2 l2 -> tid1 = tid2 /\ r1 = r2 /\ l1 = l2.
Proof.
  intros tid1 tid2 r1 r2 l1 l2 T1 T2 O1 O2 L1 L2 E.
  pose proof ks_four; pose proof pitch_ks; pose proof slab_sp.
  destruct (hsi_split tid1 blk T1 Blk r1 l1 O1 L1) as [hb1 [c1 [w1 [S1 [E1 [B1 [C1 W1]]]]]]].
  destruct (hsi_split tid2 blk T2 Blk r2 l2 O2 L2) as [hb2 [c2 [w2 [S2 [E2 [B2 [C2 W2]]]]]]].
  rewrite S1, S2 in E.
  assert (In1 : 0 <= c1 * P + (4 * w1 + z l1) < SP) by (unfold z in *; nia).
  assert (In2 : 0 <= c2 * P + (4 * w2 + z l2) < SP) by (unfold z in *; nia).
  destruct (mix_inj _ _ _ _ _ In1 In2 E) as [Hb Rest].
  destruct (mix_inj P c1 c2 (4 * w1 + z l1) (4 * w2 + z l2) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia) Rest) as [Cc Rest2].
  destruct (mix_inj 4 w1 w2 (z l1) (z l2) ltac:(unfold z; lia) ltac:(unfold z; lia) ltac:(lia)) as [Ww Ll].
  assert (Ee : v_e dims tid1 r1 = v_e dims tid2 r2) by (rewrite E1, E2; subst; reflexivity).
  unfold v_e, z in Ee; rewrite !Nat2Z.inj_mul in Ee; fold z in Ee.
  destruct (mix_inj NT (z r1) (z r2) tid1 tid2 T1 T2 ltac:(lia)) as [R Tt].
  unfold z in *; split; [exact Tt|split; lia].
Qed.

(** ** Ownership: part words *)
Lemma pidx_owner : forall tid1 tid2 b1 b2, 0 <= tid1 < NT -> 0 <= tid2 < NT -> v_dot dims tid1 = true -> v_dot dims tid2 = true ->
  (b1 < r_br dims)%nat -> (b2 < r_br dims)%nat -> v_pidx dims tid1 b1 = v_pidx dims tid2 b2 -> tid1 = tid2 /\ b1 = b2.
Proof.
  intros tid1 tid2 b1 b2 T1 T2 D1 D2 H1 H2 E; pose proof batch_groups.
  destruct (dot_split_geometry tid1 blk T1 Blk D1) as [E1 [G1 [L1 Q1]]]; destruct (dot_split_geometry tid2 blk T2 Blk D2) as [E2 [G2 [L2 Q2]]].
  rewrite !pidx_eq, !b0_eq in E.
  assert (R1 : 0 <= v_tdg dims tid1 * BR + z b1 < B) by (unfold z in *; nia).
  assert (R2 : 0 <= v_tdg dims tid2 * BR + z b2 < B) by (unfold z in *; nia).
  assert (In1 : 0 <= v_q dims tid1 < SL) by exact Q1.
  destruct (mix_inj SL _ _ _ _ Q1 Q2 E) as [Hi Qq].
  destruct (mix_inj B _ _ _ _ R1 R2 Hi) as [Ll Bb].
  destruct (mix_inj BR _ _ (z b1) (z b2) ltac:(unfold z in *; lia) ltac:(unfold z in *; lia) Bb) as [Gg Bq].
  split; [rewrite E1, E2, Gg, Ll, Qq; reflexivity|unfold z in Bq; lia].
Qed.

End Owner.

Section Thread2.
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < NT.
Hypothesis Blk : 0 <= blk < D * HU.
Let Blk2 : 0 <= blk < 2 * HU.
Proof. exact (blk_two dims _ dirs Blk Dirs). Qed.
Ltac caps := assert (NgRange: 3<=NG<=4) by (unfold r_gates;destruct (rd_lstm dims);[change (3<=4<=4)|change (3<=3<=4)];lia); pose proof (c_hidden dims Ok tid blk Tid Blk2); pose proof (c_batch dims Ok tid blk Tid Blk2);
  pose proof (c_threads dims Ok tid blk Tid Blk2); pose proof (c_units dims Ok tid blk Tid Blk2);
  pose proof (c_slices dims Ok tid blk Tid Blk2); pose proof (c_groups dims Ok tid blk Tid Blk2);
  pose proof (c_ks dims Ok tid blk Tid Blk2); pose proof (c_hu dims Ok tid blk Tid Blk2); pose proof (c_br dims Ok tid blk Tid Blk2).

(** Every hs word a dot lane reads was stored by a transfer lane of the block. *)
Lemma hs_cover : v_dot dims tid = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  exists tid' r l, 0 <= tid' < NT /\ (r < r_rounds dims)%nat /\ (l < 4)%nat /\ v_ok dims tid' r = true /\
    v_hsi dims tid' r l = s_hpos dims tid b k.
Proof.
  intros Dot b k Hb Hk; caps; pose proof ks_four; pose proof pitch_ks; pose proof slab_sp; pose proof batch_groups; pose proof vec_eq.
  destruct (dot_split_geometry tid blk Tid Blk Dot) as [Et [Tg [Lr Q]]].
  assert (Bb : 0 <= v_b0 dims tid + z b < B) by (rewrite b0_eq; unfold z in *; nia).
  set (w := z k / 4); set (l := Z.to_nat (z k mod 4)).
  pose proof (Z.div_mod (z k) 4 ltac:(lia)); pose proof (Z.mod_pos_bound (z k) 4 ltac:(lia)).
  assert (W : 0 <= w < KS4) by (unfold w; split; [apply Z.div_pos; unfold z; lia|apply Z.div_lt_upper_bound; unfold z in *; lia]).
  set (e := ((v_b0 dims tid + z b) * SL + v_q dims tid) * KS4 + w).
  assert (Re : 0 <= e < z (r_vec dims)).
  { rewrite vec_eq; unfold e; rewrite Z.mul_assoc; apply mix_lt; [apply mix_lt; [exact Bb|exact Q]|exact W]. }
  destruct (round_cover tid blk Tid Blk e Re) as [tid' [r [T' [Rr [Ve Okr]]]]].
  assert (Hl : (l < 4)%nat) by (unfold l; lia).
  destruct (hsi_split tid' blk T' Blk r l Okr Hl) as [hb [c [w' [S1 [E1 [B1 [C1 W1]]]]]]].
  rewrite Ve in E1; unfold e in E1.
  destruct (mix_inj KS4 _ _ _ _ W W1 E1) as [Hi Ww].
  destruct (mix_inj SL _ _ _ _ Q C1 Hi) as [Hhb Cq].
  exists tid', r, l; split; [exact T'|split; [exact Rr|split; [exact Hl|split; [exact Okr|]]]].
  rewrite S1, hpos_eq, slab_sp, <- Hhb, <- Cq, <- Ww; unfold l; rewrite Z2Nat.id by lia; fold w; lia.
Qed.

Lemma part_cover_geometry : forall pos, 0 <= pos < NG * U * B * SL -> exists tid' b, 0 <= tid' < NT /\ v_dot dims tid' = true /\
  (b < r_br dims)%nat /\ v_pidx dims tid' b = pos.
Proof.
  intros pos Pos; caps; pose proof batch_groups as BG; pose proof gus_eq_geometry as GE.
  assert (BRp : 0 < BR) by nia.
  pose proof (Z.div_mod pos SL ltac:(lia)) as D1; pose proof (Z.mod_pos_bound pos SL ltac:(lia)) as M1.
  set (q := pos mod SL) in *; set (rest := pos / SL) in *.
  assert (Rest : 0 <= rest < NG * U * B).
  { unfold rest; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|]].
    replace (SL * (NG * U * B)) with (NG * U * B * SL) by ring; lia. }
  pose proof (Z.div_mod rest B ltac:(lia)) as D2; pose proof (Z.mod_pos_bound rest B ltac:(lia)) as M2.
  set (lr := rest / B) in *; set (bb := rest mod B) in *.
  assert (Lr : 0 <= lr < NG * U).
  { unfold lr; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|]].
    replace (B * (NG * U)) with (NG * U * B) by ring; lia. }
  pose proof (Z.div_mod bb BR ltac:(lia)) as D3; pose proof (Z.mod_pos_bound bb BR ltac:(lia)) as M3.
  set (tg := bb / BR) in *; set (bq := bb mod BR) in *.
  assert (Tg : 0 <= tg < BS).
  { unfold tg; split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|]].
    rewrite Z.mul_comm, <- BG; lia. }
  set (t' := (tg * (NG * U) + lr) * SL + q).
  assert (Dt : 0 <= t' < BS * (NG * U) * SL) by (unfold t'; apply mix_lt; [apply mix_lt; assumption|exact M1]).
  assert (Dot : v_dot dims t' = true).
  { unfold v_dot; apply Z.ltb_lt; rewrite Nat2Z.inj_mul; fold z; rewrite GE.
    replace (NG * U * SL * BS) with (BS * (NG * U) * SL) by ring; lia. }
  assert (Nt : t' < NT).
  { pose proof (dk_dot_threads _ Ok) as DT; apply Nat2Z.inj_le in DT; rewrite !Nat2Z.inj_mul in DT; fold z in DT.
    change (z 4) with 4 in DT; replace (BS * (NG * U) * SL) with (NG * U * SL * BS) in Dt by ring; assert (NG*U*SL*BS<=4*U*SL*BS) by (repeat apply Z.mul_le_mono_nonneg_r;lia);lia. }
  destruct (dot_split_geometry t' blk ltac:(lia) Blk Dot) as [E1 [G1 [L1 Q1]]].
  assert (Ee : (v_tdg dims t' * (NG * U) + v_lr dims t') * SL + v_q dims t' = (tg * (NG * U) + lr) * SL + q) by (rewrite <- E1; reflexivity).
  destruct (mix_inj SL _ _ _ _ Q1 M1 Ee) as [Hi Qq].
  destruct (mix_inj (NG * U) _ _ _ _ L1 Lr Hi) as [Gg Ll].
  exists t', (Z.to_nat bq); split; [lia|split; [exact Dot|split; [apply Nat2Z.inj_lt; rewrite Z2Nat.id by lia; exact (proj2 M3)|]]].
  rewrite pidx_eq, b0_eq; unfold z at 2; rewrite Z2Nat.id by lia.
  rewrite Qq, Ll, Gg; change (Z.of_nat (r_br dims)) with BR; rewrite D3 in D2; rewrite D2 in D1; rewrite D1 at 1; ring.
Qed.
End Thread2.
End Layout.

(** ** Cell lanes, global words and ranges *)
Section Global.
Variable dims : rnn_dims.
Hypothesis Ok : rnn_geometry_ok dims.
Local Notation NG := (z (r_gates dims)).
Variable dirs : nat.
Hypothesis Dirs : (dirs <= 2)%nat.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation SP := (z (r_slab dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation D := (z dirs).
(** The strides of M10's [RnnStep]. *)
Hypothesis GXB : z (rd_gx_b dims) = D * (NG * H).
Hypothesis GXT : z (rd_gx_t dims) = B * z (rd_gx_b dims).
Hypothesis OUTB : z (rd_out_b dims) = D * H.
Hypothesis OUTT : z (rd_out_t dims) = B * z (rd_out_b dims).
Variable G : nat.
Hypothesis HG : (G < rd_steps dims)%nat.

Section Thread.
Variables (tid blk : Z).
Hypothesis Tid : 0 <= tid < NT.
Hypothesis Blk : 0 <= blk < D * HU.
Let Blk2 : 0 <= blk < 2 * HU.
Proof. exact (blk_two dims _ dirs Blk Dirs). Qed.
Ltac caps := assert (NgRange: 3<=NG<=4) by (unfold r_gates;destruct (rd_lstm dims);[change (3<=4<=4)|change (3<=3<=4)];lia); pose proof (c_hidden dims Ok tid blk Tid Blk2) as CH; pose proof (c_batch dims Ok tid blk Tid Blk2) as CB;
  pose proof (c_threads dims Ok tid blk Tid Blk2) as CT; pose proof (c_units dims Ok tid blk Tid Blk2) as CU;
  pose proof (c_slices dims Ok tid blk Tid Blk2) as CS; pose proof (c_hu dims Ok tid blk Tid Blk2) as CHU.
Let Bs := blk_split dims Ok dirs Dirs tid blk Tid Blk.
Lemma j0_range : 0 <= v_j0 dims blk /\ v_j0 dims blk + U <= H.
Proof. destruct (blk_parts dims Ok tid blk dirs Tid Blk Dirs) as [_ J]; exact J. Qed.

Lemma pb_split : v_pb dims tid = true -> tid = v_bu dims tid * B + v_bb dims tid /\ 0 <= v_bu dims tid < U /\ 0 <= v_bb dims tid < B.
Proof.
  intros Pb; caps; unfold v_pb in Pb; apply Z.ltb_lt in Pb; rewrite Nat2Z.inj_mul in Pb; fold z in Pb.
  unfold v_bu, v_bb; pose proof (Z.div_mod tid B ltac:(lia)); pose proof (Z.mod_pos_bound tid B ltac:(lia)).
  split; [lia|split; [split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; nia]|lia]].
Qed.
Lemma pa_split_geometry : v_pa dims tid = true -> 0 <= v_ag dims tid < NG /\ 0 <= v_au dims tid < U /\ 0 <= v_ab dims tid < B.
Proof.
  intros Pa; caps; unfold v_pa in Pa; apply Z.ltb_lt in Pa.
  rewrite !Nat2Z.inj_mul in Pa; fold z in Pa.
  unfold v_ag, v_au, v_ab, v_tdb; rewrite Nat2Z.inj_mul; fold z.
  assert (BU : 0 < B * U) by (apply Z.mul_pos; lia).
  split; [split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|replace (B * U * NG) with (NG * U * B) by ring; lia]]|].
  split; [apply Z.mod_pos_bound; lia|apply Z.mod_pos_bound; lia].
Qed.
Lemma cidx_eq : v_cidx dims tid blk = (v_d dims blk * B + v_bb dims tid) * H + (v_j0 dims blk + v_bu dims tid).
Proof. unfold v_cidx, v_ch, v_dbbb, v_db, v_bj; ring. Qed.
Lemma t_range : 0 <= v_t dims blk G < T.
Proof. unfold v_t, v_tsub, v_ph; destruct (v_dflag dims blk); unfold z; lia. Qed.
Lemma outw_eq : v_trow dims blk G + v_ocol dims tid blk =
  ((v_t dims blk G * B + v_bb dims tid) * D + v_d dims blk) * H + (v_j0 dims blk + v_bu dims tid).
Proof. unfold v_trow, v_ocol, v_oc1, v_bbob, v_dh, v_bj; rewrite OUTT, OUTB; ring. Qed.
Lemma oi_eq : forall r l, v_oi dims tid blk G r l =
  ((v_tp dims blk G * B + v_hb dims tid r) * D + v_d dims blk) * H + (v_hk dims tid r + z l).
Proof. intros; unfold v_oi, v_orow, v_ori, v_orb, v_ob2, v_ob, v_dh; rewrite OUTT, OUTB; ring. Qed.
Lemma h0i_eq : forall r l, v_h0i dims tid blk r l = (v_d dims blk * B + v_hb dims tid r) * H + (v_hk dims tid r + z l).
Proof. intros; unfold v_h0i, v_h0b, v_h0r, v_hbd, v_db; ring. Qed.
Lemma hk_range : forall r l, v_ok dims tid r = true -> (l < 4)%nat ->
  0 <= v_hk dims tid r + z l < H /\ 0 <= v_hb dims tid r < B.
Proof.
  intros r l Okr Hl; caps; pose proof (h4_eq dims Ok dirs Dirs) as HQ4; pose proof (vec_eq dims Ok dirs Dirs) as VE;
    pose proof (hidden_slices' dims Ok) as HS; pose proof (ks_four dims Ok dirs Dirs) as K4.
  unfold v_ok in Okr; apply Z.ltb_lt in Okr; rewrite VE in Okr.
  assert (Pe : 0 <= v_e dims tid r) by (unfold v_e, z in *; lia).
  unfold v_hk, v_hm, v_hb; rewrite HQ4.
  set (Q := z (r_ks dims / 4)) in *.
  assert (P4 : 0 < SL * Q) by (apply Z.mul_pos; lia).
  pose proof (Z.mod_pos_bound (v_e dims tid r) _ P4) as M.
  assert (Hq : H = SL * Q * 4) by (rewrite HS, K4; ring).
  assert (Lz : 0 <= z l < 4) by (unfold z; lia).
  split; [split; [lia|]|split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; [lia|]]].
  - lia.
  - replace (SL * Q * B) with (B * (SL * Q)) by ring; lia.
Qed.

(** *** Ranges of every access of sub-phases 1-4 *)
Lemma range_gx_geometry : v_pa dims tid = true -> 0 <= v_gidx dims tid blk G < T * z (rd_gx_t dims).
Proof.
  intros Pa; caps; destruct (pa_split_geometry Pa) as [Ag [Au Ab]]; pose proof t_range as TR; destruct Bs as [_ [Dd _]]; destruct j0_range as [J0a J0b].
  assert (E : v_gidx dims tid blk G = (v_t dims blk G * B + v_ab dims tid) * (D * (NG * H)) +
    ((v_d dims blk * NG + v_ag dims tid) * H + (v_j0 dims blk + v_au dims tid))).
  { unfold v_gidx, v_gxrow, v_gxpart, v_gxc1, v_abgx, v_bh1, v_dgh, v_agh, v_aj.
    rewrite Nat2Z.inj_mul, GXT, GXB; fold z; ring. }
  rewrite E, GXT, GXB.
  replace (T * (B * (D * (NG * H)))) with ((T * B) * (D * (NG * H))) by ring.
  apply mix_lt; [apply mix_lt; lia|].
  replace (D * (NG * H)) with ((D * NG) * H) by ring.
  apply mix_lt; [apply mix_lt; lia|lia].
Qed.
(** The cell thread's previous-hidden scratch word comes from the transfer
    lane that loaded the same logical batch row and hidden coordinate. *)
Lemma hidden_transfer_cover : v_pb dims tid=true ->
 exists writer round lane,0<=writer<NT /\ (round<r_rounds dims)%nat /\ (lane<4)%nat /\
 v_ok dims writer round=true /\ v_hb dims writer round=v_bb dims tid /\
 v_hk dims writer round+z lane=v_bj dims tid blk /\ v_hsi dims writer round lane=v_hpidx dims tid blk.
Proof.
 intros Pb;caps;destruct (pb_split Pb) as [_ [Bu Bb]];destruct j0_range as [J0 J1].
 set (j:=v_bj dims tid blk);set (b:=v_bb dims tid) in *.
 assert (J:0<=j<H) by (unfold j,v_bj;lia).
 set (K:=z (r_ks dims/4));set (Q:=z (rd_hidden dims/4)).
 pose proof (ks_four dims Ok dirs Dirs) as K4;fold K in K4.
 pose proof (h4_eq dims Ok dirs Dirs) as HQ;fold Q K in HQ.
 pose proof (hidden_slices' dims Ok) as HS.
 assert (H4:H=4*Q) by (rewrite HQ,HS,K4;ring).
 assert (Kpos:0<K) by (pose proof (c_ks dims Ok tid blk Tid Blk2);lia).
 assert (Qpos:0<Q) by lia.
 set (vec:=j/4);set (l:=j mod 4).
 pose proof (Z.div_mod j 4 ltac:(lia)) as Split;pose proof (Z.mod_pos_bound j 4 ltac:(lia)) as L;fold vec l in Split;fold l in L.
 assert (Vec:0<=vec<Q) by (unfold vec;split;[apply Z.div_pos;lia|apply Z.div_lt_upper_bound;lia]).
 set (e:=b*Q+vec).
 assert (E:0<=e<z (r_vec dims)).
 { rewrite (vec_eq dims Ok dirs Dirs);fold K;rewrite <-HQ;apply mix_lt;assumption. }
 destruct (round_cover dims Ok dirs Dirs tid blk Tid Blk e E) as (writer & round & W & R & At & Active).
 assert (Batch:v_hb dims writer round=b).
 { unfold v_hb;rewrite At;fold Q;unfold e;symmetry;apply Z.div_unique_pos with vec;[lia|ring]. }
 assert (Hk:v_hk dims writer round=4*vec).
 { unfold v_hk,v_hm;rewrite At;fold Q.
   assert (ModE:e mod Q=vec) by (unfold e;symmetry;apply Z.mod_unique_pos with b;[lia|ring]).
   rewrite ModE;ring. }
 exists writer,round,(Z.to_nat l);split;[exact W|split;[exact R|split;[lia|split;[exact Active|split;[exact Batch|split]]]]].
 - unfold z;rewrite Z2Nat.id by lia;rewrite Hk;lia.
 - set (c:=vec/K);set (r:=vec mod K).
   pose proof (Z.div_mod vec K ltac:(lia)) as SplitK;pose proof (Z.mod_pos_bound vec K Kpos) as Rk;fold c r in SplitK;fold r in Rk.
   assert (DivJ:j/z (r_ks dims)=c) by (symmetry;apply Z.div_unique_pos with (4*r+l);[lia|nia]).
   assert (ModJ:j mod z (r_ks dims)=4*r+l) by (symmetry;apply Z.mod_unique_pos with c;[lia|nia]).
   assert (DivH:(4*vec)/z (r_ks dims)=c) by (symmetry;apply Z.div_unique_pos with (4*r);[lia|nia]).
   assert (ModH:(4*vec) mod z (r_ks dims)=4*r) by (symmetry;apply Z.mod_unique_pos with c;[lia|nia]).
   unfold v_hsi,v_hsbase,v_hs1,v_hsb,v_hkp,v_hkks,v_hkm,v_hpidx,v_hp1,v_bbsp,v_bjp,v_bjks,v_bjm.
   fold j b;rewrite Batch,Hk,DivH,ModH,DivJ,ModJ;replace (z (Z.to_nat l)) with l by (unfold z;rewrite Z2Nat.id by lia;reflexivity);ring.
Qed.

Lemma range_bgx : v_pb dims tid=true -> 0<=s_bgidx dims tid blk G<T*z (rd_gx_t dims).
Proof.
 intros Pb;caps;destruct (pb_split Pb) as [_ [Bu Bb]];pose proof t_range as TR;destruct Bs as [_ [Dd _]];
 destruct j0_range as [J0 J1].
 assert (E:s_bgidx dims tid blk G=(v_t dims blk G*B+v_bb dims tid)*(D*(NG*H))+
 ((v_d dims blk*NG+2)*H+(v_j0 dims blk+v_bu dims tid))).
 { unfold s_bgidx,v_gxrow,v_bgxpart,v_bg2,v_bg1,v_bbgx,v_dgh,v_bj;rewrite !Nat2Z.inj_mul,GXT,GXB;fold z;change (z 2) with 2;ring. }
 rewrite E,GXT,GXB;replace (T*(B*(D*(NG*H)))) with ((T*B)*(D*(NG*H))) by ring.
 apply mix_lt;[apply mix_lt;lia|];replace (D*(NG*H)) with ((D*NG)*H) by ring.
 apply mix_lt;[apply mix_lt;lia|lia].
Qed.

Lemma range_cidx : v_pb dims tid = true -> 0 <= v_cidx dims tid blk < D * B * H.
Proof. intros Pb; caps; destruct (pb_split Pb) as [_ [Bu Bb]]; destruct Bs as [_ [Dd _]]; destruct j0_range as [J0a J0b]; rewrite cidx_eq.
  apply mix_lt; [apply mix_lt; lia|lia]. Qed.
Lemma range_h0i : forall r l, v_ok dims tid r = true -> (l < 4)%nat -> 0 <= v_h0i dims tid blk r l < D * B * H.
Proof. intros r l Okr Hl; caps; destruct (hk_range r l Okr Hl) as [HK1 HK2]; destruct Bs as [_ [Dd _]]; rewrite h0i_eq.
  apply mix_lt; [apply mix_lt; lia|lia]. Qed.
Lemma tp_later : v_first G = false -> 0 <= v_tp dims blk G < T /\ v_tp dims blk G <> v_t dims blk G.
Proof.
  intros First; pose proof t_range as TR; pose proof (dk_steps_max _ Ok) as TM; unfold v_first, v_ph in First; apply Z.eqb_neq in First.
  unfold v_tp, v_tprev, v_tnext, v_t, v_tsub, v_ph in *; destruct (v_dflag dims blk); [unfold z in *; lia|].
  rewrite Z.mod_small by (unfold z in *; lia); unfold z in *; lia.
Qed.
Lemma range_oi : v_first G = false -> forall r l, v_ok dims tid r = true -> (l < 4)%nat ->
  0 <= v_oi dims tid blk G r l < T * z (rd_out_t dims).
Proof.
  intros First r l Okr Hl; caps; destruct (hk_range r l Okr Hl) as [HK1 HK2]; destruct (tp_later First) as [TP1 TP2]; destruct Bs as [_ [Dd _]].
  rewrite oi_eq, OUTT, OUTB; replace (T * (B * (D * H))) with (T * B * D * H) by ring.
  apply mix_lt; [apply mix_lt; [apply mix_lt; lia|lia]|lia].
Qed.
Lemma range_hsi : forall r l, v_ok dims tid r = true -> (l < 4)%nat -> 0 <= v_hsi dims tid r l < B * SP.
Proof.
  intros r l Okr Hl; pose proof (ks_four dims Ok dirs Dirs); pose proof (pitch_ks dims dirs Dirs); pose proof (slab_sp dims dirs Dirs).
  destruct (hsi_split dims Ok dirs Dirs tid blk Tid Blk r l Okr Hl) as [hb [c [w [S1 [_ [B1 [C1 W1]]]]]]].
  rewrite S1; apply mix_lt; [exact B1|].
  assert (Lz : 0 <= z l < 4) by (unfold z; lia).
  rewrite (slab_sp dims dirs Dirs); apply mix_lt; [exact C1|]; lia.
Qed.
Lemma range_hpos : v_dot dims tid = true -> forall b k, (b < r_br dims)%nat -> (k < r_ks dims)%nat ->
  0 <= s_hpos dims tid b k < B * SP.
Proof.
  intros Dot b k Hb Hk; caps; pose proof (pitch_ks dims dirs Dirs); pose proof (slab_sp dims dirs Dirs); pose proof (batch_groups dims Ok dirs Dirs).
  destruct (dot_split_geometry dims Ok dirs Dirs tid blk Tid Blk Dot) as [_ [Tg [_ Q]]].
  assert (Zb : 0 <= z b < z (r_br dims)) by (unfold z; lia). assert (Zk : 0 <= z k < z (r_ks dims)) by (unfold z; lia).
  rewrite hpos_eq, b0_eq, <- Z.add_assoc; apply mix_lt; [|rewrite (slab_sp dims dirs Dirs); apply mix_lt; lia].
  rewrite (batch_groups dims Ok dirs Dirs); split; [apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia|]. apply Z.lt_le_trans with ((v_tdg dims tid + 1) * z (r_br dims)); [lia|].
  apply Z.mul_le_mono_nonneg_r; lia.
Qed.
Lemma range_pidx_geometry : v_dot dims tid = true -> forall b, (b < r_br dims)%nat -> 0 <= v_pidx dims tid b < NG * U * B * SL.
Proof.
  intros Dot b Hb; caps; pose proof (batch_groups dims Ok dirs Dirs).
  destruct (dot_split_geometry dims Ok dirs Dirs tid blk Tid Blk Dot) as [_ [Tg [Lr Q]]].
  assert (Zb : 0 <= z b < z (r_br dims)) by (unfold z; lia).
  assert (Bb : 0 <= v_tdg dims tid * z (r_br dims) + z b < B).
  { rewrite (batch_groups dims Ok dirs Dirs); split; [apply Z.add_nonneg_nonneg; [apply Z.mul_nonneg_nonneg|]; lia|]. apply Z.lt_le_trans with ((v_tdg dims tid + 1) * z (r_br dims)); [lia|].
    apply Z.mul_le_mono_nonneg_r; lia. }
  rewrite pidx_eq, b0_eq; apply mix_lt; [apply mix_lt; lia|lia].
Qed.
Lemma range_pbase_geometry : v_pa dims tid = true -> forall q, (q < rd_slices dims)%nat -> 0 <= v_pbase dims tid + z q < NG * U * B * SL.
Proof.
  intros Pa q Hq; caps; destruct (pa_split_geometry Pa) as [Ag [Au Ab]].
  assert (Zq : 0 <= z q < SL) by (unfold z; lia).
  unfold v_pbase, v_pbab, v_pbb, v_agua, v_agu; apply mix_lt; [apply mix_lt; [apply mix_lt; lia|lia]|lia].
Qed.
Lemma range_act_geometry : v_pa dims tid = true -> 0 <= tid < NG * U * B.
Proof.
  intros Pa; unfold v_pa in Pa; apply Z.ltb_lt in Pa; rewrite !Nat2Z.inj_mul in Pa; fold z in Pa; lia.
Qed.
Lemma range_abase_geometry : v_pb dims tid = true -> forall g, (g < r_gates dims)%nat ->
  0 <= v_abase dims tid + z (g * (rd_units dims * rd_batch dims)) < NG * U * B.
Proof.
  intros Pb g Hg; caps; destruct (pb_split Pb) as [_ [Bu Bb]].
  assert (Zg : 0 <= z g < NG) by (unfold z; lia).
  unfold v_abase, v_bub; rewrite !Nat2Z.inj_mul; fold z.
  replace (v_bu dims tid * B + v_bb dims tid + z g * (U * B)) with ((z g * U + v_bu dims tid) * B + v_bb dims tid) by ring.
  apply mix_lt; [apply mix_lt; lia|lia].
Qed.
Lemma range_outw : v_pb dims tid = true -> 0 <= v_trow dims blk G + v_ocol dims tid blk < T * z (rd_out_t dims).
Proof.
  intros Pb; caps; destruct (pb_split Pb) as [_ [Bu Bb]]; pose proof t_range as TR; destruct Bs as [_ [Dd _]]; destruct j0_range as [J0a J0b].
  rewrite outw_eq, OUTT, OUTB; replace (T * (B * (D * H))) with (T * B * D * H) by ring.
  apply mix_lt; [apply mix_lt; [apply mix_lt; lia|lia]|lia].
Qed.
End Thread.

(** *** Ownership of the global words *)
Lemma cell_owner : forall tid1 blk1 tid2 blk2 b1 b2 j1 j2 d1 d2,
  0 <= tid1 < NT -> 0 <= blk1 < D * HU -> 0 <= tid2 < NT -> 0 <= blk2 < D * HU ->
  v_pb dims tid1 = true -> v_pb dims tid2 = true ->
  v_bb dims tid1 = b1 -> v_bb dims tid2 = b2 -> v_j0 dims blk1 + v_bu dims tid1 = j1 -> v_j0 dims blk2 + v_bu dims tid2 = j2 ->
  v_d dims blk1 = d1 -> v_d dims blk2 = d2 -> b1 = b2 -> j1 = j2 -> d1 = d2 -> blk1 = blk2 /\ tid1 = tid2.
Proof.
  intros tid1 blk1 tid2 blk2 b1 b2 j1 j2 d1 d2 T1 K1 T2 K2 P1 P2 <- <- <- <- <- <- Eb Ej Ed.
  destruct (pb_split tid1 blk1 T1 K1 P1) as [E1 [U1 _]]; destruct (pb_split tid2 blk2 T2 K2 P2) as [E2 [U2 _]].
  destruct (blk_split dims Ok dirs Dirs tid1 blk1 T1 K1) as [S1 [_ J1]]; destruct (blk_split dims Ok dirs Dirs tid2 blk2 T2 K2) as [S2 [_ J2]].
  unfold v_j0 in Ej; destruct (mix_inj U _ _ _ _ U1 U2 Ej) as [Jb Bu].
  split; [rewrite S1, S2, Ed, Jb; reflexivity|rewrite E1, E2, Bu, Eb; reflexivity].
Qed.
Lemma cidx_owner : forall tid1 blk1 tid2 blk2,
  0 <= tid1 < NT -> 0 <= blk1 < D * HU -> 0 <= tid2 < NT -> 0 <= blk2 < D * HU ->
  v_pb dims tid1 = true -> v_pb dims tid2 = true -> v_cidx dims tid1 blk1 = v_cidx dims tid2 blk2 -> blk1 = blk2 /\ tid1 = tid2.
Proof.
  intros tid1 blk1 tid2 blk2 T1 K1 T2 K2 P1 P2 E; rewrite !cidx_eq in E.
  destruct (pb_split tid1 blk1 T1 K1 P1) as [_ [U1 B1]]; destruct (pb_split tid2 blk2 T2 K2 P2) as [_ [U2 B2]].
  destruct (j0_range tid1 blk1 T1 K1) as [J1a J1b]; destruct (j0_range tid2 blk2 T2 K2) as [J2a J2b].
  assert (X1 : 0 <= v_j0 dims blk1 + v_bu dims tid1 < H) by lia; assert (X2 : 0 <= v_j0 dims blk2 + v_bu dims tid2 < H) by lia.
  destruct (mix_inj H _ _ _ _ X1 X2 E) as [Hi Jj].
  destruct (mix_inj B _ _ _ _ B1 B2 Hi) as [Dd Bb].
  exact (cell_owner tid1 blk1 tid2 blk2 _ _ _ _ _ _ T1 K1 T2 K2 P1 P2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Bb Jj Dd).
Qed.
Lemma outw_owner : forall tid1 blk1 tid2 blk2,
  0 <= tid1 < NT -> 0 <= blk1 < D * HU -> 0 <= tid2 < NT -> 0 <= blk2 < D * HU ->
  v_pb dims tid1 = true -> v_pb dims tid2 = true ->
  v_trow dims blk1 G + v_ocol dims tid1 blk1 = v_trow dims blk2 G + v_ocol dims tid2 blk2 -> blk1 = blk2 /\ tid1 = tid2.
Proof.
  intros tid1 blk1 tid2 blk2 T1 K1 T2 K2 P1 P2 E; rewrite !outw_eq in E.
  destruct (pb_split tid1 blk1 T1 K1 P1) as [_ [U1 B1]]; destruct (pb_split tid2 blk2 T2 K2 P2) as [_ [U2 B2]].
  destruct (j0_range tid1 blk1 T1 K1) as [J1a J1b]; destruct (j0_range tid2 blk2 T2 K2) as [J2a J2b].
  destruct (blk_split dims Ok dirs Dirs tid1 blk1 T1 K1) as [_ [D1 _]]; destruct (blk_split dims Ok dirs Dirs tid2 blk2 T2 K2) as [_ [D2 _]].
  assert (X1 : 0 <= v_j0 dims blk1 + v_bu dims tid1 < H) by lia; assert (X2 : 0 <= v_j0 dims blk2 + v_bu dims tid2 < H) by lia.
  destruct (mix_inj H _ _ _ _ X1 X2 E) as [Hi Jj].
  destruct (mix_inj D _ _ _ _ D1 D2 Hi) as [Hi2 Dd].
  destruct (mix_inj B _ _ _ _ B1 B2 Hi2) as [_ Bb].
  exact (cell_owner tid1 blk1 tid2 blk2 _ _ _ _ _ _ T1 K1 T2 K2 P1 P2 eq_refl eq_refl eq_refl eq_refl eq_refl eq_refl Bb Jj Dd).
Qed.
(** A phase reads out row [tp] of its direction and writes row [t]: never the same word. *)
Lemma out_read_write : forall tid1 blk1 tid2 blk2 r l,
  0 <= tid1 < NT -> 0 <= blk1 < D * HU -> 0 <= tid2 < NT -> 0 <= blk2 < D * HU ->
  v_first G = false -> v_ok dims tid1 r = true -> (l < 4)%nat -> v_pb dims tid2 = true ->
  v_oi dims tid1 blk1 G r l <> v_trow dims blk2 G + v_ocol dims tid2 blk2.
Proof.
  intros tid1 blk1 tid2 blk2 r l T1 K1 T2 K2 First Okr Hl P2 E; rewrite oi_eq, outw_eq in E.
  destruct (hk_range tid1 blk1 T1 K1 r l Okr Hl) as [Hk Hb]; destruct (pb_split tid2 blk2 T2 K2 P2) as [_ [U2 B2]].
  destruct (j0_range tid2 blk2 T2 K2) as [J2a J2b].
  destruct (blk_split dims Ok dirs Dirs tid1 blk1 T1 K1) as [_ [D1 _]]; destruct (blk_split dims Ok dirs Dirs tid2 blk2 T2 K2) as [_ [D2 _]].
  assert (X2 : 0 <= v_j0 dims blk2 + v_bu dims tid2 < H) by lia.
  destruct (mix_inj H _ _ _ _ Hk X2 E) as [Hi _].
  destruct (mix_inj D _ _ _ _ D1 D2 Hi) as [Hi2 Dd].
  destruct (mix_inj B _ _ _ _ Hb B2 Hi2) as [Tt _].
  destruct (tp_later blk1 First) as [_ Ne].
  apply Ne; rewrite Tt; unfold v_t, v_dflag; rewrite Dd; reflexivity.
Qed.
End Global.

(** Specialize the gate-dependent bounds to the original four-gate interface. *)
Section LstmGeometry.
Variable dims:rnn_dims.
Hypothesis Ok:rnn_dims_ok dims.
Variable dirs:nat.
Hypothesis Dirs:(dirs<=2)%nat.
Local Notation U := (z (rd_units dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation H := (z (rd_hidden dims)).
Local Notation BS := (z (rd_groups dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Hypothesis GXB:z (rd_gx_b dims)=z dirs*(4*H).
Hypothesis GXT:z (rd_gx_t dims)=B*z (rd_gx_b dims).
Variable G:nat.
Hypothesis HG:(G<rd_steps dims)%nat.
Variables tid blk:Z.
Hypothesis Tid:0<=tid<NT.
Hypothesis Blk:0<=blk<z dirs*z (rd_hidden dims/rd_units dims).
Let G4:r_gates dims=4%nat.
Proof. unfold r_gates;rewrite (dk_lstm _ Ok);reflexivity. Qed.
Lemma gus_eq : z (r_gates dims * rd_units dims * rd_slices dims) = 4 * U * SL.
Proof. pose proof (gus_eq_geometry dims) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma dot_split : v_dot dims tid = true ->
  tid = (v_tdg dims tid * (4 * U) + v_lr dims tid) * SL + v_q dims tid /\
  0 <= v_tdg dims tid < BS /\ 0 <= v_lr dims tid < 4 * U /\ 0 <= v_q dims tid < SL.
Proof. pose proof (dot_split_geometry dims Ok dirs Dirs tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma part_cover : forall pos, 0 <= pos < 4 * U * B * SL -> exists tid' b, 0 <= tid' < NT /\ v_dot dims tid' = true /\
  (b < r_br dims)%nat /\ v_pidx dims tid' b = pos.
Proof. pose proof (part_cover_geometry dims Ok dirs Dirs tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma pa_split : v_pa dims tid = true -> 0 <= v_ag dims tid < 4 /\ 0 <= v_au dims tid < U /\ 0 <= v_ab dims tid < B.
Proof. pose proof (pa_split_geometry dims Ok dirs Dirs G HG tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma range_gx : v_pa dims tid = true -> 0 <= v_gidx dims tid blk G < T * z (rd_gx_t dims).
Proof. pose proof (range_gx_geometry dims Ok dirs Dirs ltac:(rewrite G4;exact GXB) GXT G HG tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma range_pidx : v_dot dims tid = true -> forall b, (b < r_br dims)%nat -> 0 <= v_pidx dims tid b < 4 * U * B * SL.
Proof. pose proof (range_pidx_geometry dims Ok dirs Dirs G HG tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma range_pbase : v_pa dims tid = true -> forall q, (q < rd_slices dims)%nat -> 0 <= v_pbase dims tid + z q < 4 * U * B * SL.
Proof. pose proof (range_pbase_geometry dims Ok dirs Dirs G HG tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
Lemma range_act : v_pa dims tid = true -> 0 <= tid < 4 * U * B.
Proof. pose proof HG;pose proof Tid;pose proof Blk;pose proof Dirs;replace 4 with (z (r_gates dims)) by (rewrite G4;reflexivity);eapply range_act_geometry;eauto. Qed.
Lemma range_abase : v_pb dims tid = true -> forall g, (g < 4)%nat ->
  0 <= v_abase dims tid + z (g * (rd_units dims * rd_batch dims)) < 4 * U * B.
Proof. pose proof (range_abase_geometry dims Ok dirs Dirs G HG tid blk Tid Blk) as Bound;try rewrite G4 in Bound;try rewrite G4;exact Bound. Qed.
End LstmGeometry.
