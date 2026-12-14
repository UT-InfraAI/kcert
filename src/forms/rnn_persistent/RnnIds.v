(** * Identity arithmetic of the persistent recurrent-layer kernel (start of milestone 7)

    Every id is [tag + 128 * index] with [tag < 128]; two ids are equal exactly when their tags and indices
    are. [id_tag] / [id_index] recover them; the kernel's classes (arguments 0-7, singletons 8, constant operands
    9, families 10-119, scratch 120-122, bodies 127) are therefore pairwise distinct, and within a class the id
    determines the index. These are the freshness facts every [bind_fresh] of a thread run needs. *)

From Stdlib Require Import Arith.PeanoNat Lia.
From Kcert.Forms.rnn_persistent Require Import RnnKernel.

Definition id_tag (id : nat) := id mod 128.
Definition id_index (id : nat) := id / 128.

Lemma tagged_parts : forall tag index, tag < 128 -> id_tag (tag + 128 * index) = tag /\ id_index (tag + 128 * index) = index.
Proof.
  intros tag index Lt; unfold id_tag, id_index.
  pose proof (Nat.div_mod_eq (tag + 128 * index) 128) as E.
  pose proof (Nat.mod_upper_bound (tag + 128 * index) 128 ltac:(lia)) as M.
  assert (Q : (tag + 128 * index) / 128 = index) by nia.
  split; [rewrite Q in E; lia|exact Q].
Qed.

Lemma tagged_inj : forall t1 i1 t2 i2, t1 < 128 -> t2 < 128 -> t1 + 128 * i1 = t2 + 128 * i2 -> t1 = t2 /\ i1 = i2.
Proof. intros; lia. Qed.

Lemma kid_tag : forall s, id_tag (kid s) = 8. Proof. intros; exact (proj1 (tagged_parts 8 s ltac:(lia))). Qed.
Lemma kc_tag : forall s, id_tag (kc s) = 9. Proof. intros; exact (proj1 (tagged_parts 9 s ltac:(lia))). Qed.
Lemma fam_tag : forall f i, f < 128 -> id_tag (fam f i) = f. Proof. intros f i Lt; exact (proj1 (tagged_parts f i Lt)). Qed.
Lemma body_id_tag : forall n, id_tag (body_id n) = body_tag. Proof. intros; exact (proj1 (tagged_parts 127 n ltac:(lia))). Qed.

Lemma kid_inj : forall s s', kid s = kid s' -> s = s'. Proof. unfold kid; intros; lia. Qed.
Lemma kc_inj : forall s s', kc s = kc s' -> s = s'. Proof. unfold kc; intros; lia. Qed.
Lemma fam_inj : forall f i f' i', f < 128 -> f' < 128 -> fam f i = fam f' i' -> f = f' /\ i = i'.
Proof. unfold fam; intros; lia. Qed.
Lemma lane_inj : forall r l r' l', l < 4 -> l' < 4 -> lane r l = lane r' l' -> r = r' /\ l = l'.
Proof. unfold lane; intros; lia. Qed.

(** Different tags, different ids. *)
Lemma tag_neq : forall a b, id_tag a <> id_tag b -> a <> b.
Proof. intros a b N E; apply N; rewrite E; reflexivity. Qed.

(** The arguments and scratch ids are their own tags. *)
Lemma small_tag : forall id, id < 128 -> id_tag id = id.
Proof. intros id Lt; unfold id_tag; apply Nat.mod_small; exact Lt. Qed.

(** Unfold every named id to its [tag + 128 * index] form (for [lia] on id equalities). *)
Ltac unfold_ids_in H := unfold id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act, id_tid, id_blk, id_d, id_jb, id_j0, id_dot, id_tmg, id_lr, id_q, id_tdg, id_b0, id_lrg, id_lru, id_rowg, id_row1, id_row, id_dghh, id_rowh, id_wb1, id_qks, id_wbase, id_pa, id_ab, id_tdb, id_au, id_ag, id_aj, id_dgh, id_agh, id_bh1, id_bidx, id_abgx, id_gxc1, id_gxpart, id_cand, id_agu, id_agua, id_pbb, id_pbab, id_pbase, id_pb, id_bb, id_bu, id_bj, id_bub, id_abase, id_db, id_dbbb, id_ch, id_cidx, id_bbob, id_dh, id_oc1, id_ocol, id_bbgx, id_bg1, id_bg2, id_bgxpart, id_bbsp, id_bjks, id_bjp, id_bjm, id_hp1, id_hpidx, id_qp, id_lrb, id_dflag, id_zero, id_one, id_tm1, id_fzero, id_abias, id_blb, id_first, id_last, id_tsub, id_t, id_tnext, id_tprev, id_tp, id_orow, id_trow, id_gxrow, id_agx, id_gidx, id_gld, id_cold, id_cin, id_cld, id_bgx, id_bgidx, id_bgld, id_gh, id_a, id_hprev, id_oidx, id_phase, id_lo, id_hi, id_st, id_kk, id_kq, id_kl, id_kb, id_kr, id_kg, id_widx, id_wl, id_w, id_b0b, id_hb1, id_hbase, id_pl2, id_pl3, id_pidx, id_e, id_ok, id_hb, id_hm, id_hk, id_hbd, id_h0r, id_h0b, id_ob, id_ob2, id_orb, id_hsb, id_hkks, id_hkp, id_hkm, id_hs1, id_hsbase, id_h0i, id_ori, id_hsi, id_hv, id_iv, id_lv, id_oi, id_aval, kid, kc, fam, lane, body_id in H.
Ltac unfold_names := unfold id_whh, id_bhh, id_gx, id_h0, id_c0, id_out, id_cn, id_hn, id_hs, id_part, id_act, id_tid, id_blk, id_d, id_jb, id_j0, id_dot, id_tmg, id_lr, id_q, id_tdg, id_b0, id_lrg, id_lru, id_rowg, id_row1, id_row, id_dghh, id_rowh, id_wb1, id_qks, id_wbase, id_pa, id_ab, id_tdb, id_au, id_ag, id_aj, id_dgh, id_agh, id_bh1, id_bidx, id_abgx, id_gxc1, id_gxpart, id_cand, id_agu, id_agua, id_pbb, id_pbab, id_pbase, id_pb, id_bb, id_bu, id_bj, id_bub, id_abase, id_db, id_dbbb, id_ch, id_cidx, id_bbob, id_dh, id_oc1, id_ocol, id_bbgx, id_bg1, id_bg2, id_bgxpart, id_bbsp, id_bjks, id_bjp, id_bjm, id_hp1, id_hpidx, id_qp, id_lrb, id_dflag, id_zero, id_one, id_tm1, id_fzero, id_abias, id_blb, id_first, id_last, id_tsub, id_t, id_tnext, id_tprev, id_tp, id_orow, id_trow, id_gxrow, id_agx, id_gidx, id_gld, id_cold, id_cin, id_cld, id_bgx, id_bgidx, id_bgld, id_gh, id_a, id_hprev, id_oidx, id_phase, id_lo, id_hi, id_st, id_kk, id_kq, id_kl, id_kb, id_kr, id_kg, id_widx, id_wl, id_w, id_b0b, id_hb1, id_hbase, id_pl2, id_pl3, id_pidx, id_e, id_ok, id_hb, id_hm, id_hk, id_hbd, id_h0r, id_h0b, id_ob, id_ob2, id_orb, id_hsb, id_hkks, id_hkp, id_hkm, id_hs1, id_hsbase, id_h0i, id_ori, id_hsi, id_hv, id_iv, id_lv, id_oi, id_aval.
