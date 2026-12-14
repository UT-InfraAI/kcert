(** * TF32 operand range and fixed-point facts shared by the convolution machines. *)
From Stdlib Require Import ZArith.ZArith Lists.List Bool.Bool Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import FloatingBits.
From Kcert.Spec.target Require Import Tf32Numerics WgmmaTf32Numerics.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction WgmmaTf32Contraction WgmmaConvContraction.
From Kcert.Analyses.tf32mma Require Import Tf32MmaChain Tf32MmaOutput.
From Kcert.Analyses.numerics Require Import WgmmaConvNumerics.
Import ListNotations.
Open Scope Z_scope.

(** ** The precondition *)
Definition wcf_wordb (raw:Z) : bool := wg_operand_okb raw && wc_fixedb raw.
Definition wcf_words_in_range (words:nat->Z) : Prop := forall i,wcf_wordb (words i)=true.

Lemma wcf_zero : wcf_wordb 0=true.
Proof. vm_compute;reflexivity. Qed.
Lemma wcf_rna : forall raw,floating_raw_valid Binary32 raw -> wcf_wordb raw=true -> tf32_rna_word raw=raw.
Proof.
  intros raw Valid Ok;unfold wcf_wordb in Ok;apply Bool.andb_true_iff in Ok as [Ok Fixed].
  apply tf32_rna_word_fixed.
  - unfold tf32_wordb;rewrite Bool.andb_true_iff;split;[apply floating_raw_validb_spec;exact Valid|exact Fixed].
  - unfold wg_operand_okb in Ok;apply Bool.andb_true_iff in Ok as [Small _].
    unfold tf32_nan_wordb;unfold tc_smallb in Small;apply Z.ltb_lt in Small;apply Z.ltb_ge.
    unfold tc_limit,tf32_infinity_bits in *;lia.
Qed.

Open Scope nat_scope.
Lemma wcf_unit_a_in_range : forall s g rows x t half,wcf_words_in_range x ->
  forall i,wcf_wordb (wc_unit_a s g rows x t half i)=true.
Proof.
  intros s g rows x t half X i;unfold wc_unit_a,wc_virtual_raw.
  destruct (wc_slot_liveb _ _ _ _ _);[|exact wcf_zero].
  destruct (_ && _);[apply X|exact wcf_zero].
Qed.
Lemma wcf_unit_b_in_range : forall s w,wcf_words_in_range w -> forall i,wcf_wordb (wc_unit_b s w i)=true.
Proof. intros s w W i;unfold wc_unit_b;destruct (Nat.ltb _ _);[apply W|exact wcf_zero]. Qed.

(** ** The guard holds on every unit *)
Lemma wcf_wg_guard : forall shape (a b:nat->Z) tile,(forall i,wg_operand_okb (a i)=true) ->
  (forall i,wg_operand_okb (b i)=true) -> wg_guardb shape a b tile=true.
Proof.
  intros shape a b tile A B;unfold wg_guardb;apply Bool.andb_true_iff;split;apply forallb_forall;intros r _;
    (destruct (Nat.ltb _ _);[apply forallb_forall;intros k _;first [apply A|apply B]|reflexivity]).
Qed.
Lemma wcf_guard : forall s g rows w x t half,wcf_words_in_range w -> wcf_words_in_range x ->
  wc_guardb s g rows w x t half=true.
Proof.
  intros s g rows w x t half W X.
  assert (A:forall i,wcf_wordb (wc_unit_a s g rows x t half i)=true) by exact (wcf_unit_a_in_range s g rows x t half X).
  assert (B:forall i,wcf_wordb (wc_unit_b s w i)=true) by exact (wcf_unit_b_in_range s w W).
  unfold wc_guardb;apply Bool.andb_true_iff;split.
  - apply wcf_wg_guard;intros i;[specialize (A i)|specialize (B i)];unfold wcf_wordb in *;
      apply Bool.andb_true_iff in A as [A _] || apply Bool.andb_true_iff in B as [B _];assumption.
  - unfold wc_fixed_tileb;apply Bool.andb_true_iff;split;apply forallb_forall;intros r _;apply forallb_forall;intros k _.
    + specialize (A (wg_index (wc_unit_shape s) r k));unfold wcf_wordb in A;apply Bool.andb_true_iff in A as [_ A];exact A.
    + specialize (B (wg_index (wc_unit_shape s) r k));unfold wcf_wordb in B;apply Bool.andb_true_iff in B as [_ B];exact B.
Qed.

(** ** Raw staged images are the guarded machine's images *)
Lemma wcf_unit_steps : forall s,wg_steps (wc_unit_shape s)=tg_steps s.
Proof. intros s;unfold wg_steps,wc_unit_shape,wc_depth;cbn [wg_depth];rewrite Nat.mul_comm,Nat.div_mul by lia;reflexivity. Qed.

(** ** The precondition on the words a run reads
    A run reads input words only of active batches and weight words only of real output channels and terms:
    the A word of a live slot of a stepped tile is an input word of a batch below [tg_active_batches s rows]
    ([wc_slot_liveb]; a rectangular tile lies in one batch, below that count when the tile is stepped), and so
    below [wcf_input_words s rows]; the B word of channel [oc < OC] at term [k < K] is below
    [wcf_weight_words s]. So the precondition is needed only below those counts ([wcf_words_below]): an earlier
    stage that writes the input of the active batches and the whole weight meets it, whatever the rest of the
    views holds. *)
Open Scope nat_scope.
Definition wcf_words_below (n:nat) (words:nat->Z) : Prop := forall i,i<n -> wcf_wordb (words i)=true.
Definition wcf_input_words s rows := tg_active_batches s rows*(tg_in_channels s*tg_plane s).
Definition wcf_weight_words s := tg_out_channels s*tg_terms s.

Lemma wcf_words_in_range_below : forall n words,wcf_words_in_range words -> wcf_words_below n words.
Proof. intros n words All i _;apply All. Qed.

Lemma wcf_axis_in : forall pad extent v,tg_axis_inb pad extent v=true -> pad<=v /\ v-pad<extent.
Proof. intros pad extent v Inb;unfold tg_axis_inb in Inb;apply Bool.andb_true_iff in Inb as [L H];
  apply Nat.leb_le in L;apply Nat.ltb_lt in H;lia. Qed.

Lemma wcf_input_at_bound : forall s b ic vd vh vw,ic<tg_in_channels s ->
  tg_axis_inb (tg_pad_d s) (tg_depth s) vd=true -> tg_axis_inb (tg_pad_h s) (tg_height s) vh=true ->
  tg_axis_inb (tg_pad_w s) (tg_width s) vw=true ->
  tg_input_at s b ic vd vh vw<(b+1)*(tg_in_channels s*tg_plane s).
Proof.
  intros s b ic vd vh vw Ic D H W.
  apply wcf_axis_in in D as [_ D];apply wcf_axis_in in H as [_ H];apply wcf_axis_in in W as [_ W].
  unfold tg_input_at,tg_plane.
  set (d:=vd-tg_pad_d s) in *;set (h:=vh-tg_pad_h s) in *;set (w:=vw-tg_pad_w s) in *.
  set (DD:=tg_depth s) in *;set (HH:=tg_height s) in *;set (WW:=tg_width s) in *;set (C:=tg_in_channels s) in *.
  assert (S1:d*HH+h<DD*HH) by (assert (d*HH+HH<=DD*HH) by (rewrite <-Nat.mul_succ_l;apply Nat.mul_le_mono_r;lia);lia).
  assert (Sp:(d*HH+h)*WW+w<DD*HH*WW).
  { assert ((d*HH+h)*WW+WW<=DD*HH*WW) by (rewrite <-Nat.mul_succ_l;apply Nat.mul_le_mono_r;lia);lia. }
  assert (Ch:(b*C+ic)*(DD*HH*WW)+DD*HH*WW<=(b+1)*(C*(DD*HH*WW))) by nia.
  lia.
Qed.


Lemma wcf_weight_index_bound : forall s oc k,oc<tg_out_channels s -> k<tg_terms s ->
  tg_weight_index s oc k<wcf_weight_words s.
Proof.
  intros s oc k Oc K;unfold tg_weight_index,wcf_weight_words;unfold tg_terms in *.
  destruct (tg_taps s) as [|taps] eqn:Taps;[lia|].
  set (C:=tg_in_channels s) in *;set (O:=tg_out_channels s) in *.
  destruct (tg_weight_flipped s).
  - unfold tg_term_channel;rewrite Taps.
    assert (Ch:k/S taps<C) by (apply Nat.Div0.div_lt_upper_bound;lia).
    pose proof (Nat.mod_upper_bound k (S taps) ltac:(lia)).
    assert ((k/S taps*O+oc)*S taps+S taps<=O*(C*S taps)) by nia.
    lia.
  - nia.
Qed.

Lemma wcf_unit_b_below : forall s w,wcf_words_below (wcf_weight_words s) w ->
  forall oc k,oc<tg_out_channels s -> k<wc_depth s -> wcf_wordb (wc_unit_b s w (wg_index (wc_unit_shape s) oc k))=true.
Proof.
  intros s w W oc k Oc Kd;unfold wc_unit_b.
  assert (Q:wg_index (wc_unit_shape s) oc k/wc_depth s=oc).
  { unfold wg_index;cbn [wg_depth wc_unit_shape];rewrite Nat.div_add_l by lia;rewrite Nat.div_small by exact Kd;lia. }
  assert (R:wg_index (wc_unit_shape s) oc k mod wc_depth s=k).
  { unfold wg_index;cbn [wg_depth wc_unit_shape];rewrite Nat.add_comm,Nat.Div0.mod_add;apply Nat.mod_small;exact Kd. }
  rewrite Q,R.
  destruct (Nat.ltb_spec k (tg_terms s)) as [K|K];[|exact wcf_zero].
  apply W,wcf_weight_index_bound;assumption.
Qed.

Lemma wcf_wg_guard_below : forall shape (a b:nat->Z),(forall i,wg_operand_okb (a i)=true) ->
  (forall n k,n<wg_cols shape -> k<wg_depth shape -> wg_operand_okb (b (wg_index shape n k))=true) ->
  wg_guardb shape a b 0=true.
Proof.
  intros shape a b A B;unfold wg_guardb;apply Bool.andb_true_iff;split;apply forallb_forall;intros r _.
  - destruct (Nat.ltb _ _);[apply forallb_forall;intros k _;apply A|reflexivity].
  - destruct (Nat.ltb_spec (wg_tile_col shape 0+r) (wg_cols shape)) as [L|_];[|reflexivity].
    apply forallb_forall;intros k Kin;apply in_seq in Kin;apply B;[exact L|lia].
Qed.
