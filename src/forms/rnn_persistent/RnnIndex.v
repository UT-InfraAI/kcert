(** * Closed forms of the persistent RNN kernel's values (milestone 7)

    Every SSA id the kernel binds outside the gate and cell bodies has a specified value [rnn_value id]: a
    closed form of the thread id [tid], the block id [blk], the phase [ph] and the words the thread loaded
    ([ld phase view position] is the binding a load of [view] at [position] returns in block phase [phase]).
    The values of index ids are affine/div/mod expressions in (tid, blk, ph) with the kernel's constants; the
    flags are Booleans; the loaded words are [ld]; the guarded loads are the loaded word or +0.

    [rnn_value] is defined by the id's tag and index ([RnnIds]); [value_kid], [value_kc], [value_fam] rewrite
    it to the per-class tables [single_value], [const_value], [fam_value]. *)

From Stdlib Require Import Lists.List ZArith.ZArith Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ScalarOps ScalarSemantics FloatingBits FloatingValue FloatingOps ExecutionOutcome RuntimeTypes
  RuntimeBinding Structured StructuredIR.
From Kcert.Forms.rnn_persistent Require Import RnnKernel RnnIds RnnRun.
Import ListNotations.
Open Scope Z_scope.

Section Values.
Variable dims : rnn_dims.
Local Notation H := (z (rd_hidden dims)).
Local Notation B := (z (rd_batch dims)).
Local Notation U := (z (rd_units dims)).
Local Notation SL := (z (rd_slices dims)).
Local Notation BS := (z (rd_groups dims)).
Local Notation NT := (z (rd_threads dims)).
Local Notation T := (z (rd_steps dims)).
Local Notation G := (z (r_gates dims)).
Local Notation KS := (z (r_ks dims)).
Local Notation P := (z (r_pitch dims)).
Local Notation SP := (z (r_slab dims)).
Local Notation BR := (z (r_br dims)).
Local Notation HU := (z (rd_hidden dims / rd_units dims)).
Local Notation GUS := (z (r_gates dims * rd_units dims * rd_slices dims)).
Variables (tid blk : Z) (ph : nat).
Variable ld : nat -> nat -> Z -> runtime_binding.

(** ** Prologue *)
Definition v_d := blk / HU.
Definition v_jb := blk mod HU.
Definition v_j0 := v_jb * U.
Definition v_dot := tid <? z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims).
Definition v_tmg := tid mod GUS.
Definition v_lr := v_tmg / SL.
Definition v_q := tid mod SL.
Definition v_tdg := tid / GUS.
Definition v_b0 := v_tdg * BR.
Definition v_lrg := v_lr / U.
Definition v_lru := v_lr mod U.
Definition v_rowg := v_lrg * H.
Definition v_row1 := v_rowg + v_j0.
Definition v_row := v_row1 + v_lru.
Definition v_dghh := v_d * z (r_gates dims * rd_hidden dims * rd_hidden dims).
Definition v_rowh := v_row * H.
Definition v_wb1 := v_dghh + v_rowh.
Definition v_qks := v_q * KS.
Definition v_wbase := v_wb1 + v_qks.
Definition v_pa := tid <? z (r_gates dims * rd_units dims * rd_batch dims).
Definition v_ab := tid mod B.
Definition v_tdb := tid / B.
Definition v_au := v_tdb mod U.
Definition v_ag := tid / z (rd_batch dims * rd_units dims).
Definition v_aj := v_j0 + v_au.
Definition v_dgh := v_d * z (r_gates dims * rd_hidden dims).
Definition v_agh := v_ag * H.
Definition v_bh1 := v_dgh + v_agh.
Definition v_bidx := v_bh1 + v_aj.
Definition v_abgx := v_ab * z (rd_gx_b dims).
Definition v_gxc1 := v_abgx + v_bh1.
Definition v_gxpart := v_gxc1 + v_aj.
Definition v_cand := v_ag =? 2.
Definition v_agu := v_ag * U.
Definition v_agua := v_agu + v_au.
Definition v_pbb := v_agua * B.
Definition v_pbab := v_pbb + v_ab.
Definition v_pbase := v_pbab * SL.
Definition v_pb := tid <? z (rd_units dims * rd_batch dims).
Definition v_bb := tid mod B.
Definition v_bu := tid / B.
Definition v_bj := v_j0 + v_bu.
Definition v_bub := v_bu * B.
Definition v_abase := v_bub + v_bb.
Definition v_db := v_d * B.
Definition v_dbbb := v_db + v_bb.
Definition v_ch := v_dbbb * H.
Definition v_cidx := v_ch + v_bj.
Definition v_bbob := v_bb * z (rd_out_b dims).
Definition v_dh := v_d * H.
Definition v_oc1 := v_bbob + v_dh.
Definition v_ocol := v_oc1 + v_bj.
Definition v_bbgx := v_bb * z (rd_gx_b dims).
Definition v_bg1 := v_bbgx + v_dgh.
Definition v_bg2 := v_bg1 + z (2 * rd_hidden dims).
Definition v_bgxpart := v_bg2 + v_bj.
Definition v_bbsp := v_bb * SP.
Definition v_bjks := v_bj / KS.
Definition v_bjp := v_bjks * P.
Definition v_bjm := v_bj mod KS.
Definition v_hp1 := v_bbsp + v_bjp.
Definition v_hpidx := v_hp1 + v_bjm.
Definition v_qp := v_q * P.
Definition v_lrb := v_lr * B.
(** Per dot row [b]. *)
Definition v_b0b (b : nat) := v_b0 + z b.
Definition v_hb1 b := v_b0b b * SP.
Definition v_hbase b := v_hb1 b + v_qp.
Definition v_pl2 b := v_lrb + v_b0b b.
Definition v_pl3 b := v_pl2 b * SL.
Definition v_pidx b := v_pl3 b + v_q.
(** Per transfer round [r]. *)
Definition v_e (r : nat) := tid + z (r * rd_threads dims).
Definition v_ok r := v_e r <? z (r_vec dims).
Definition v_hb r := v_e r / z (rd_hidden dims / 4).
Definition v_hm r := v_e r mod z (rd_hidden dims / 4).
Definition v_hk r := v_hm r * 4.
Definition v_hbd r := v_db + v_hb r.
Definition v_h0r r := v_hbd r * H.
Definition v_h0b r := v_h0r r + v_hk r.
Definition v_ob r := v_hb r * z (rd_out_b dims).
Definition v_ob2 r := v_ob r + v_dh.
Definition v_orb r := v_ob2 r + v_hk r.
Definition v_hsb r := v_hb r * SP.
Definition v_hkks r := v_hk r / KS.
Definition v_hkp r := v_hkks r * P.
Definition v_hkm r := v_hk r mod KS.
Definition v_hs1 r := v_hsb r + v_hkp r.
Definition v_hsbase r := v_hs1 r + v_hkm r.
Definition v_h0i r (l : nat) := v_h0b r + z l.
Definition v_ori r (l : nat) := v_orb r + z l.
Definition v_hsi r (l : nat) := v_hsbase r + z l.

(** ** Segment, sub-phase 1 *)
Definition v_ph := z ph.
Definition v_first := v_ph =? 0.
Definition v_last := v_ph =? T - 1.
Definition v_tsub := T - 1 - v_ph.
Definition v_dflag := negb (v_d =? 0).
Definition v_t := if v_dflag then v_tsub else v_ph.
Definition v_tnext := v_t + 1.
Definition v_tprev := (v_t - 1) mod 2^64.
Definition v_tp := if v_dflag then v_tnext else v_tprev.
Definition v_orow := v_tp * z (rd_out_t dims).
Definition v_trow := v_t * z (rd_out_t dims).
Definition v_gxrow := v_t * z (rd_gx_t dims).
Definition v_gidx := v_gxrow + v_gxpart.
Definition v_oi r l := v_orow + v_ori r l.

(** The FP32 zero. *)
Definition fzero := wordb 0.

(** Prologue loads (block phase 0). *)
Definition v_wl (k : nat) := ld 0 id_whh (v_wbase + z k).
Definition v_w (k : nat) := if v_dot then v_wl k else fzero.
Definition v_blb := ld 0 id_bhh v_bidx.
Definition v_abias := if v_pa then v_blb else fzero.

(** ** The value tables *)
Definition single_value (s : nat) : runtime_binding :=
  match s with
  | 1%nat => idx tid | 2%nat => idx blk | 3%nat => idx v_d | 4%nat => idx v_jb | 5%nat => idx v_j0 | 6%nat => flagb v_dot | 7%nat => idx v_tmg
  | 8%nat => idx v_lr | 9%nat => idx v_q | 10%nat => idx v_tdg | 11%nat => idx v_b0 | 12%nat => idx v_lrg | 13%nat => idx v_lru | 14%nat => idx v_rowg
  | 15%nat => idx v_row1 | 16%nat => idx v_row | 17%nat => idx v_dghh | 18%nat => idx v_rowh | 19%nat => idx v_wb1 | 20%nat => idx v_qks
  | 21%nat => idx v_wbase | 22%nat => flagb v_pa | 23%nat => idx v_ab | 24%nat => idx v_tdb | 25%nat => idx v_au | 26%nat => idx v_ag
  | 27%nat => idx v_aj | 28%nat => idx v_dgh | 29%nat => idx v_agh | 30%nat => idx v_bh1 | 31%nat => idx v_bidx | 32%nat => idx v_abgx
  | 33%nat => idx v_gxc1 | 34%nat => idx v_gxpart | 35%nat => flagb v_cand | 36%nat => idx v_agu | 37%nat => idx v_agua | 38%nat => idx v_pbb
  | 39%nat => idx v_pbab | 40%nat => idx v_pbase | 41%nat => flagb v_pb | 42%nat => idx v_bb | 43%nat => idx v_bu | 44%nat => idx v_bj
  | 45%nat => idx v_bub | 46%nat => idx v_abase | 47%nat => idx v_db | 48%nat => idx v_dbbb | 49%nat => idx v_ch | 50%nat => idx v_cidx
  | 51%nat => idx v_bbob | 52%nat => idx v_dh | 53%nat => idx v_oc1 | 54%nat => idx v_ocol | 55%nat => idx v_bbgx | 56%nat => idx v_bg1
  | 57%nat => idx v_bg2 | 58%nat => idx v_bgxpart | 59%nat => idx v_bbsp | 60%nat => idx v_bjks | 61%nat => idx v_bjp | 62%nat => idx v_bjm
  | 63%nat => idx v_hp1 | 64%nat => idx v_hpidx | 65%nat => idx v_qp | 66%nat => idx v_lrb | 67%nat => flagb v_dflag | 68%nat => idx 0
  | 69%nat => idx 1 | 70%nat => idx (T - 1) | 71%nat => fzero | 72%nat => v_abias | 73%nat => v_blb
  | 200%nat => flagb v_first | 201%nat => flagb v_last | 202%nat => idx v_tsub | 203%nat => idx v_t | 204%nat => idx v_tnext
  | 205%nat => idx v_tprev | 206%nat => idx v_tp | 207%nat => idx v_orow | 208%nat => idx v_trow | 209%nat => idx v_gxrow
  | 211%nat => idx v_gidx
  | 230%nat => idx v_ph | 231%nat => idx 0 | 232%nat => idx T | 233%nat => idx 1
  | _ => idx 0
  end.
(** The constant operand [kc s] of [i_opc] / [i_cmpc]. *)
Definition const_value (s : nat) : Z :=
  match s with
  | 3%nat => HU | 4%nat => HU | 5%nat => U | 6%nat => z (r_gates dims * rd_units dims * rd_slices dims * rd_groups dims) | 7%nat => GUS
  | 8%nat => SL | 9%nat => SL | 10%nat => GUS | 11%nat => BR | 12%nat => U | 13%nat => U | 14%nat => H
  | 17%nat => z (r_gates dims * rd_hidden dims * rd_hidden dims) | 18%nat => H | 20%nat => KS
  | 22%nat => z (r_gates dims * rd_units dims * rd_batch dims) | 23%nat => B | 24%nat => B | 25%nat => U
  | 26%nat => z (rd_batch dims * rd_units dims) | 28%nat => z (r_gates dims * rd_hidden dims) | 29%nat => H
  | 32%nat => z (rd_gx_b dims) | 35%nat => 2 | 36%nat => U | 38%nat => B | 40%nat => SL
  | 41%nat => z (rd_units dims * rd_batch dims) | 42%nat => B | 43%nat => B | 45%nat => B | 47%nat => B | 49%nat => H
  | 51%nat => z (rd_out_b dims) | 52%nat => H | 55%nat => z (rd_gx_b dims) | 57%nat => z (2 * rd_hidden dims) | 59%nat => SP
  | 60%nat => KS | 61%nat => P | 62%nat => KS | 65%nat => P | 66%nat => B
  | 207%nat => z (rd_out_t dims) | 208%nat => z (rd_out_t dims) | 209%nat => z (rd_gx_t dims)
  | _ => 0
  end.
Definition round_value (f r : nat) : runtime_binding :=
  match f with
  | 30%nat => idx (v_e r) | 31%nat => flagb (v_ok r) | 32%nat => idx (v_hb r) | 33%nat => idx (v_hm r) | 34%nat => idx (v_hk r)
  | 35%nat => idx (v_hbd r) | 36%nat => idx (v_h0r r) | 37%nat => idx (v_h0b r) | 38%nat => idx (v_ob r) | 39%nat => idx (v_ob2 r)
  | 40%nat => idx (v_orb r) | 41%nat => idx (v_hsb r) | 42%nat => idx (v_hkks r) | 43%nat => idx (v_hkp r) | 44%nat => idx (v_hkm r)
  | 45%nat => idx (v_hs1 r) | 46%nat => idx (v_hsbase r)
  | 90%nat => idx (z (r_vec dims)) | 91%nat => idx (z (rd_hidden dims / 4)) | 92%nat => idx 4 | 93%nat => idx H
  | 94%nat => idx (z (rd_out_b dims)) | 95%nat => idx SP | 96%nat => idx KS | 97%nat => idx P
  | _ => idx 0
  end.
Definition lane_value (f r l : nat) : runtime_binding :=
  match f with
  | 47%nat => idx (v_h0i r l) | 48%nat => idx (v_ori r l) | 49%nat => idx (v_hsi r l) | 53%nat => idx (v_oi r l)
  | _ => idx 0
  end.
Definition fam_value (f i : nat) : runtime_binding :=
  match f with
  | 13%nat => idx (z i) | 14%nat => idx (z i) | 15%nat => idx (z i) | 16%nat => idx (z i) | 17%nat => idx (z (i * rd_threads dims))
  | 18%nat => idx (z (i * rd_units dims * rd_batch dims))
  | 10%nat => idx (v_wbase + z i) | 11%nat => v_wl i | 12%nat => v_w i
  | 20%nat => idx (v_b0b i) | 21%nat => idx (v_hb1 i) | 22%nat => idx (v_hbase i) | 23%nat => idx (v_pl2 i) | 24%nat => idx (v_pl3 i)
  | 25%nat => idx (v_pidx i) | 26%nat => idx SP | 27%nat => idx SL
  | 47%nat | 48%nat | 49%nat | 53%nat => lane_value f (i / 4) (i mod 4)
  | _ => round_value f i
  end.

Definition rnn_value (id : nat) : runtime_binding :=
  if Nat.eqb (id_tag id) 8 then single_value (id_index id)
  else if Nat.eqb (id_tag id) 9 then idx (const_value (id_index id))
  else fam_value (id_tag id) (id_index id).

Lemma value_kid : forall s, rnn_value (kid s) = single_value s.
Proof. intros s; unfold rnn_value, kid; destruct (tagged_parts 8 s ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma value_kc : forall s, rnn_value (kc s) = idx (const_value s).
Proof. intros s; unfold rnn_value, kc; destruct (tagged_parts 9 s ltac:(lia)) as [-> ->]; reflexivity. Qed.
Lemma value_fam : forall f i, (f < 128)%nat -> f <> 8%nat -> f <> 9%nat -> rnn_value (fam f i) = fam_value f i.
Proof.
  intros f i Lt N8 N9; unfold rnn_value, fam; destruct (tagged_parts f i Lt) as [-> ->].
  apply Nat.eqb_neq in N8, N9; rewrite N8, N9; reflexivity.
Qed.
Lemma value_lane : forall f r l, (l < 4)%nat -> (f = 47 \/ f = 48 \/ f = 49 \/ f = 53)%nat ->
  rnn_value (fam f (lane r l)) = lane_value f r l.
Proof.
  intros f r l Lt F; rewrite value_fam by lia; unfold lane.
  assert (Ediv : ((4 * r + l) / 4)%nat = r) by (symmetry; apply Nat.div_unique with l; lia).
  assert (Emod : ((4 * r + l) mod 4)%nat = l) by (symmetry; apply Nat.mod_unique with r; lia).
  destruct F as [->|[->|[->| ->]]]; cbn [fam_value]; rewrite Ediv, Emod; reflexivity.
Qed.
End Values.
