(** * The kernel's addresses in M10's coordinates (milestone 9, LSTM)

    [rnn_layout kd sd dirs]: the kernel dimensions ([RnnKernel.rnn_dims]) and M10's ([RnnStep.rnn_dims]) describe
    the same layer: 4 gates, the same H, B, S, T, [dirs] directions, and the kernel's gx / out strides are the
    row-major ones of M10's layouts (gx [T, B, dirs*4H], out [T, B, dirs*H]).

    For a thread [tid] of block [blk] with direction [d = v_d] at phase [G], each address the kernel computes is
    M10's flat index of the corresponding source coordinate:
    - [idx_time]: the step's time [v_t = rn_time d G]; [idx_tprev]: at [G > 0] the previous step's time
      [v_tp = rn_time d (G-1)] (the row of out the h words are read from);
    - cell thread (unit [bu = tid / B], row [bb = tid mod B], [j = j0 + bu]): [idx_out] (the out word
      [v_trow + v_ocol = rn_out_index (rn_time d G) bb d j]), [idx_cn] ([v_cidx = rn_state_index d bb j]),
      [idx_act] (the act word of gate [g] it reads is the one gate thread [g*U*B + tid] writes);
    - gate thread (gate [ag], unit [au], row [ab], [j = j0 + au]): [idx_gx] ([v_gidx = rn_gx_index (rn_time d G)
      ab d (ag*H + j)]), [idx_bias] ([v_bidx = rn_bias_index d (ag*H + j)]), [idx_part] (its partial [q] is the
      word the dot thread of row [ag*U + au], batch row [ab], slice [q] writes);
    - dot thread (row [lr], gate row [n = (lr/U)*H + j0 + lr mod U], slice [q]): [idx_w] ([v_wbase + k =
      rn_w_index d n (q*KS + k)]);
    - every thread, round [r], lane [l] (row [hb], column [hk + l]): [idx_h0] ([v_h0i = rn_state_index d hb (hk+l)]),
      [idx_hout] (at [G > 0]: [v_oi = rn_out_index (rn_time d (G-1)) hb d (hk+l)]). *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import RuntimeBinding.
From Kcert.Analyses.grid Require Import RnnStep.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun RnnIndex RnnEnv RnnSeg1.
Open Scope Z_scope.

Record rnn_layout_for (count:nat) (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims) : Prop := {
  ly_gates : rn_gates sd = count;
  ly_hidden : rn_hidden sd = rd_hidden kd;
  ly_batch : rn_batch sd = rd_batch kd;
  ly_slices : rn_slices sd = rd_slices kd;
  ly_steps : rn_steps sd = rd_steps kd;
  ly_dirs : (rn_dirs sd <= 2)%nat;
  ly_gx_b : rd_gx_b kd = (rn_dirs sd * (count * rd_hidden kd))%nat;
  ly_gx_t : rd_gx_t kd = (rd_batch kd * rd_gx_b kd)%nat;
  ly_out_b : rd_out_b kd = (rn_dirs sd * rd_hidden kd)%nat;
  ly_out_t : rd_out_t kd = (rd_batch kd * rd_out_b kd)%nat;
}.

Arguments ly_gates {count} kd sd _.
Arguments ly_hidden {count} kd sd _.
Arguments ly_batch {count} kd sd _.
Arguments ly_slices {count} kd sd _.
Arguments ly_steps {count} kd sd _.
Arguments ly_dirs {count} kd sd _.
Arguments ly_gx_b {count} kd sd _.
Arguments ly_gx_t {count} kd sd _.
Arguments ly_out_b {count} kd sd _.
Arguments ly_out_t {count} kd sd _.
Definition rnn_layout := rnn_layout_for 4.

Section Index.
Variable count:nat.
Variables (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims).
Hypothesis L : rnn_layout_for count kd sd.
Variables (tid blk : Z) (G : nat).
Hypothesis HG : (G < rd_steps kd)%nat.
Hypothesis Ok0 : rnn_geometry_ok kd.
Variable d : nat.
Hypothesis Ed : v_d kd blk = z d.
Hypothesis Ld : (d < 2)%nat.

Lemma z_mul : forall a b, z (a * b) = z a * z b.
Proof. intros; unfold z; apply Nat2Z.inj_mul. Qed.
Lemma z_add : forall a b, z (a + b) = z a + z b.
Proof. intros; unfold z; apply Nat2Z.inj_add. Qed.

Lemma idx_time : v_t kd blk G = z (rn_time sd d G).
Proof.
  unfold v_t, v_dflag, v_tsub, v_ph, rn_time; rewrite Ed, (ly_steps _ _ L).
  destruct d as [|[|]]; cbn; unfold z; lia.
Qed.
Lemma idx_tprev : (0 < G)%nat -> v_tp kd blk G = z (rn_time sd d (G - 1)).
Proof.
  intros Pos; unfold v_tp, v_tnext, v_tprev, v_t, v_dflag, v_tsub, v_ph, rn_time; rewrite Ed, (ly_steps _ _ L).
  destruct d as [|[|]]; cbn; unfold z; [|lia|lia].
  pose proof (dk_steps_max _ Ok0) as Mx; unfold z in Mx; rewrite Z.mod_small by lia; lia.
Qed.

Ltac zify_dims := unfold z in *; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul, ?Nat2Z.inj_sub in * by lia.

(** *** The cell thread *)
Variables (b j : nat).
Hypothesis Eb : v_bb kd tid = z b.
Hypothesis Ej : v_bj kd tid blk = z j.

Theorem idx_out : v_trow kd blk G + v_ocol kd tid blk = z (rn_out_index sd (rn_time sd d G) b d j).
Proof.
  unfold v_trow, v_ocol, v_oc1, v_bbob, v_dh; rewrite idx_time, Eb, Ej, Ed.
  unfold rn_out_index; rewrite (ly_out_t _ _ L), (ly_out_b _ _ L), (ly_batch _ _ L), (ly_hidden _ _ L).
  zify_dims; lia.
Qed.
Theorem idx_cn : v_cidx kd tid blk = z (rn_state_index sd d b j).
Proof.
  unfold v_cidx, v_ch, v_dbbb, v_db; rewrite Eb, Ej, Ed.
  unfold rn_state_index; rewrite (ly_batch _ _ L), (ly_hidden _ _ L); zify_dims; lia.
Qed.
End Index.
Arguments idx_time {count}.
Arguments idx_tprev {count}.
Arguments idx_out {count}.
Arguments idx_cn {count}.


Section Threads.
Variables (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims).
Hypothesis L : rnn_layout kd sd.
Hypothesis Ok : rnn_dims_ok kd.
Variables (tid blk : Z) (G : nat).
Variable d : nat.
Hypothesis Ed : v_d kd blk = z d.
Hypothesis Ld : (d < 2)%nat.
Hypothesis Tid : 0 <= tid.

Lemma batch_pos : 0 < z (rd_batch kd).
Proof. pose proof (dk_batch _ Ok); unfold z; lia. Qed.
Lemma units_pos : 0 < z (rd_units kd).
Proof. pose proof (dk_units _ Ok); unfold z; lia. Qed.

(** *** The act words: the cell thread [tid] reads, for gate [g], the word gate thread [g*U*B + tid] writes. *)
Hypothesis Geometry:rnn_geometry_ok kd.
Theorem idx_act_count : forall g, (g < r_gates kd)%nat -> tid < z (rd_units kd * rd_batch kd) ->
  let tid' := v_abase kd tid + z (g * rd_units kd * rd_batch kd) in
  v_ag kd tid' = z g /\ v_au kd tid' = v_bu kd tid /\ v_ab kd tid' = v_bb kd tid /\ v_pa kd tid' = true.
Proof.
  intros g Lg Lt tid'; assert (PB:0<z (rd_batch kd)) by (pose proof (dk_batch _ Geometry);unfold z;lia); assert (PU:0<z (rd_units kd)) by (pose proof (dk_units _ Geometry);unfold z;lia).
  unfold tid', v_ag, v_au, v_tdb, v_ab, v_bu, v_bb, v_pa, v_abase, v_bub, v_bu, v_bb in *; rewrite !z_mul in *.
  set (B := z (rd_batch kd)) in *; set (U := z (rd_units kd)) in *.
  pose proof (Z.div_mod tid B ltac:(lia)) as Dm; pose proof (Z.mod_pos_bound tid B PB) as Mb.
  set (bu := tid / B) in *; set (bb := tid mod B) in *.
  assert (Bu : 0 <= bu < U) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
  assert (E1 : (bu * B + bb + z g * U * B) mod B = bb) by (symmetry; apply Z.mod_unique_pos with (bu + z g * U); [lia|ring]).
  assert (E2 : (bu * B + bb + z g * U * B) / B = bu + z g * U) by (symmetry; apply Z.div_unique_pos with bb; [lia|ring]).
  assert (E3 : (bu + z g * U) mod U = bu) by (symmetry; apply Z.mod_unique_pos with (z g); [lia|ring]).
  assert (E4 : (bu * B + bb + z g * U * B) / (B * U) = z g) by (symmetry; apply Z.div_unique_pos with (bu * B + bb); [nia|ring]).
  split; [exact E4|split; [rewrite E2; exact E3|split; [exact E1|]]].
  apply Z.ltb_lt;rewrite ?z_mul;fold B U.
  assert (z g < z (r_gates kd)) by (unfold z;lia);nia.
Qed.
Theorem idx_act : forall g, (g < 4)%nat -> tid < z (rd_units kd * rd_batch kd) ->
  let tid' := v_abase kd tid + z (g * rd_units kd * rd_batch kd) in
  v_ag kd tid' = z g /\ v_au kd tid' = v_bu kd tid /\ v_ab kd tid' = v_bb kd tid /\ v_pa kd tid' = true.
Proof.
  intros g Lg Lt tid'; pose proof batch_pos as PB; pose proof units_pos as PU.
  unfold tid', v_ag, v_au, v_tdb, v_ab, v_bu, v_bb, v_pa, v_abase, v_bub, v_bu, v_bb in *; rewrite !z_mul in *.
  set (B := z (rd_batch kd)) in *; set (U := z (rd_units kd)) in *.
  pose proof (Z.div_mod tid B ltac:(lia)) as Dm; pose proof (Z.mod_pos_bound tid B PB) as Mb.
  set (bu := tid / B) in *; set (bb := tid mod B) in *.
  assert (Bu : 0 <= bu < U) by (split; [apply Z.div_pos; lia|apply Z.div_lt_upper_bound; lia]).
  assert (E1 : (bu * B + bb + z g * U * B) mod B = bb) by (symmetry; apply Z.mod_unique_pos with (bu + z g * U); [lia|ring]).
  assert (E2 : (bu * B + bb + z g * U * B) / B = bu + z g * U) by (symmetry; apply Z.div_unique_pos with bb; [lia|ring]).
  assert (E3 : (bu + z g * U) mod U = bu) by (symmetry; apply Z.mod_unique_pos with (z g); [lia|ring]).
  assert (E4 : (bu * B + bb + z g * U * B) / (B * U) = z g) by (symmetry; apply Z.div_unique_pos with (bu * B + bb); [nia|ring]).
  split; [exact E4|split; [rewrite E2; exact E3|split; [exact E1|]]].
  unfold r_gates; rewrite (dk_lstm _ Ok); apply Z.ltb_lt; rewrite ?z_mul; fold B U.
  assert (z g <= 3) by (unfold z; lia); change (z 4) with 4; nia.
Qed.
End Threads.

(** *** Gate, dot and round threads *)
Section GeneralIndices.
Variable count:nat.
Variables (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims).
Hypothesis L : rnn_layout_for count kd sd.
Hypothesis Ok : rnn_geometry_ok kd.
Variables (tid blk : Z) (G : nat).
Hypothesis HG : (G < rd_steps kd)%nat.
Variable d : nat.
Hypothesis Ed : v_d kd blk = z d.
Hypothesis Ld : (d < 2)%nat.
Hypothesis GateCount:r_gates kd=count.
Ltac lay := unfold rn_gx_index, rn_bias_index, rn_w_index, rn_state_index, rn_out_index, rn_rows;
  rewrite ?(ly_gx_t _ _ L), ?(ly_gx_b _ _ L), ?(ly_out_t _ _ L), ?(ly_out_b _ _ L), ?(ly_batch _ _ L), ?(ly_hidden _ _ L),
    ?(ly_gates _ _ L), ?GateCount; unfold z in *; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul in *; lia.

(** The gate thread of gate [ag], row [ab], column [j = j0 + au]. *)
Variables (ag ab j : nat).
Hypothesis Eag : v_ag kd tid = z ag.
Hypothesis Eab : v_ab kd tid = z ab.
Hypothesis Ej : v_aj kd tid blk = z j.
Theorem idx_gx_general : v_gidx kd tid blk G = z (rn_gx_index sd (rn_time sd d G) ab d (ag * rd_hidden kd + j)).
Proof.
  unfold v_gidx, v_gxrow, v_gxpart, v_gxc1, v_abgx, v_bh1, v_dgh, v_agh.
  rewrite (idx_time kd sd L blk G HG d Ed Ld), Eag, Eab, Ej, Ed; lay.
Qed.
Theorem idx_bias_general : v_bidx kd tid blk = z (rn_bias_index sd d (ag * rd_hidden kd + j)).
Proof. unfold v_bidx, v_bh1, v_dgh, v_agh; rewrite Eag, Ej, Ed; lay. Qed.
(** Its partial [q] is the word the dot thread of row [ag*U + au], batch row [ab], slice [q] writes. *)
Theorem idx_part_general : forall tid2 b' q, v_lr kd tid2 = v_agua kd tid -> v_b0b kd tid2 b' = v_ab kd tid -> v_q kd tid2 = z q ->
  v_pidx kd tid2 b' = v_pbase kd tid + z q.
Proof.
  intros tid2 b' q Elr Eb0 Eq; unfold v_pidx, v_pl3, v_pl2, v_lrb, v_pbase, v_pbab, v_pbb; rewrite Elr, Eb0, Eq; reflexivity.
Qed.

(** The dot thread: gate row [n = v_row], slice [q], word [k]. *)
Theorem idx_w_general : forall n q k, v_row kd tid blk = z n -> v_q kd tid = z q ->
  v_wbase kd tid blk + z k = z (rn_w_index sd d n (q * r_ks kd + k)).
Proof.
  intros n q k En Eq; unfold v_wbase, v_wb1, v_dghh, v_rowh, v_qks; rewrite En, Eq, Ed; lay.
Qed.

(** Round [r], lane [l]: row [hb], column [hk + l]. *)
Theorem idx_h0_general : forall r l hb hk, v_hb kd tid r = z hb -> v_hk kd tid r = z hk ->
  v_h0i kd tid blk r l = z (rn_state_index sd d hb (hk + l)).
Proof. intros r l hb hk Ehb Ehk; unfold v_h0i, v_h0b, v_h0r, v_hbd, v_db; rewrite Ehb, Ehk, Ed; lay. Qed.
Theorem idx_hout_general : forall r l hb hk, (0 < G)%nat -> v_hb kd tid r = z hb -> v_hk kd tid r = z hk ->
  v_oi kd tid blk G r l = z (rn_out_index sd (rn_time sd d (G - 1)) hb d (hk + l)).
Proof.
  intros r l hb hk Pos Ehb Ehk; unfold v_oi, v_orow, v_ori, v_orb, v_ob2, v_ob, v_dh.
  rewrite (idx_tprev kd sd L blk G HG Ok d Ed Ld Pos), Ehb, Ehk, Ed; lay.
Qed.

Theorem idx_cell_gx : forall b hidden, v_bb kd tid=z b -> v_bj kd tid blk=z hidden ->
  s_bgidx kd tid blk G=z (rn_gx_index sd (rn_time sd d G) b d (2*rd_hidden kd+hidden)).
Proof.
 intros b hidden Eb Ej';unfold s_bgidx,v_gxrow,v_bgxpart,v_bg2,v_bg1,v_bbgx,v_dgh.
 rewrite (idx_time kd sd L blk G HG d Ed Ld),Eb,Ej',Ed;lay.
Qed.
End GeneralIndices.

Section More.
Variables (kd : RnnKernel.rnn_dims) (sd : RnnStep.rnn_dims).
Hypothesis L : rnn_layout kd sd.
Hypothesis Ok : rnn_dims_ok kd.
Variables (tid blk : Z) (G : nat).
Hypothesis HG : (G < rd_steps kd)%nat.
Variable d : nat.
Hypothesis Ed : v_d kd blk = z d.
Hypothesis Ld : (d < 2)%nat.
Lemma four_gates : r_gates kd = 4%nat.
Proof. unfold r_gates; rewrite (dk_lstm _ Ok); reflexivity. Qed.
Ltac lay := unfold rn_gx_index, rn_bias_index, rn_w_index, rn_state_index, rn_out_index, rn_rows;
  rewrite ?(ly_gx_t _ _ L), ?(ly_gx_b _ _ L), ?(ly_out_t _ _ L), ?(ly_out_b _ _ L), ?(ly_batch _ _ L), ?(ly_hidden _ _ L),
    ?(ly_gates _ _ L), ?four_gates; unfold z in *; rewrite ?Nat2Z.inj_add, ?Nat2Z.inj_mul in *; lia.

(** The gate thread of gate [ag], row [ab], column [j = j0 + au]. *)
Variables (ag ab j : nat).
Hypothesis Eag : v_ag kd tid = z ag.
Hypothesis Eab : v_ab kd tid = z ab.
Hypothesis Ej : v_aj kd tid blk = z j.
Theorem idx_gx : v_gidx kd tid blk G = z (rn_gx_index sd (rn_time sd d G) ab d (ag * rd_hidden kd + j)).
Proof.
  unfold v_gidx, v_gxrow, v_gxpart, v_gxc1, v_abgx, v_bh1, v_dgh, v_agh.
  rewrite (idx_time kd sd L blk G HG d Ed Ld), Eag, Eab, Ej, Ed; lay.
Qed.
Theorem idx_bias : v_bidx kd tid blk = z (rn_bias_index sd d (ag * rd_hidden kd + j)).
Proof. unfold v_bidx, v_bh1, v_dgh, v_agh; rewrite Eag, Ej, Ed; lay. Qed.
(** Its partial [q] is the word the dot thread of row [ag*U + au], batch row [ab], slice [q] writes. *)
Theorem idx_part : forall tid2 b' q, v_lr kd tid2 = v_agua kd tid -> v_b0b kd tid2 b' = v_ab kd tid -> v_q kd tid2 = z q ->
  v_pidx kd tid2 b' = v_pbase kd tid + z q.
Proof.
  intros tid2 b' q Elr Eb0 Eq; unfold v_pidx, v_pl3, v_pl2, v_lrb, v_pbase, v_pbab, v_pbb; rewrite Elr, Eb0, Eq; reflexivity.
Qed.

(** The dot thread: gate row [n = v_row], slice [q], word [k]. *)
Theorem idx_w : forall n q k, v_row kd tid blk = z n -> v_q kd tid = z q ->
  v_wbase kd tid blk + z k = z (rn_w_index sd d n (q * r_ks kd + k)).
Proof.
  intros n q k En Eq; unfold v_wbase, v_wb1, v_dghh, v_rowh, v_qks; rewrite En, Eq, Ed; lay.
Qed.

(** Round [r], lane [l]: row [hb], column [hk + l]. *)
Theorem idx_h0 : forall r l hb hk, v_hb kd tid r = z hb -> v_hk kd tid r = z hk ->
  v_h0i kd tid blk r l = z (rn_state_index sd d hb (hk + l)).
Proof. intros r l hb hk Ehb Ehk; unfold v_h0i, v_h0b, v_h0r, v_hbd, v_db; rewrite Ehb, Ehk, Ed; lay. Qed.
Theorem idx_hout : forall r l hb hk, (0 < G)%nat -> v_hb kd tid r = z hb -> v_hk kd tid r = z hk ->
  v_oi kd tid blk G r l = z (rn_out_index sd (rn_time sd d (G - 1)) hb d (hk + l)).
Proof.
  intros r l hb hk Pos Ehb Ehk; unfold v_oi, v_orow, v_ori, v_orb, v_ob2, v_ob, v_dh.
  rewrite (idx_tprev kd sd L blk G HG Ok d Ed Ld Pos), Ehb, Ehk, Ed; lay.
Qed.
End More.
