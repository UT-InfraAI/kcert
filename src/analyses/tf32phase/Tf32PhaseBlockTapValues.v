(** The source word of each output of a block-tap [packed_conv] source: the machine model's declared
    word [tq_source_chain s (tb_weight_view s w) x] over the caller's initial input words [x] and
    packed weight words [w] (spec/machine/Tf32PhaseBlockTapContraction.v). *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction Tf32PhaseBlockTapContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceFold Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvBody Tf32ConvValues.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseWindow Tf32PhaseBody
 Tf32PhaseBlockTapTemplate Tf32PhaseBlockTapFacts Tf32PhaseBlockTapBody Tf32PhaseBlockTapKernel.
Import ListNotations.
Open Scope Z_scope.

(** The packed address of output channel [oc] and term [t] is the packed position of the caller's
    weight word [tq_weight_index s oc t]. *)
Lemma tb_zweight_pack : forall s oc t,(0<tq_taps s)%nat -> (oc<tq_out_channels s)%nat ->
  tb_zweight s (Z.of_nat oc) (Z.of_nat t)=
  Z.of_nat (tb_pack s (t/tq_taps s) oc (tq_taps s-1-t mod tq_taps s)).
Proof.
  intros s oc t T Oc;unfold tb_zweight,tb_zpack,tb_pack;cbv zeta.
  set (taps:=tq_taps s) in *.
  pose proof (Nat.mod_upper_bound t taps ltac:(lia)) as M.
  replace (Z.of_nat t/Z.of_nat taps) with (Z.of_nat (t/taps)%nat) by (rewrite Nat2Z.inj_div;reflexivity).
  replace (Z.of_nat t mod Z.of_nat taps) with (Z.of_nat (t mod taps)%nat) by (rewrite Nat2Z.inj_mod;reflexivity).
  rewrite tg_flip_mod by lia.
  set (ic:=(t/taps)%nat).
  replace ((Z.of_nat ic mod 8) mod 4) with (Z.of_nat ic mod 4)
    by (symmetry;apply Z.mod_mod_divide;exists 2;reflexivity).
  assert (Sub:Z.of_nat (taps-1-t mod taps)=Z.of_nat taps-1-Z.of_nat (t mod taps)) by lia.
  repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul|rewrite Nat2Z.inj_div|rewrite Nat2Z.inj_mod|rewrite Sub].
  change (Z.of_nat 8) with 8;change (Z.of_nat 4) with 4;change (Z.of_nat 2) with 2;change (Z.of_nat 32) with 32;
    change (Z.of_nat 1) with 1.
  ring.
Qed.
Lemma tb_weight_view_index : forall s w oc t,(0<tq_taps s)%nat -> (oc<tq_out_channels s)%nat ->
  tb_weight_view s w (tq_weight_index s oc t)=w (tb_pack s (t/tq_taps s) oc (tq_taps s-1-t mod tq_taps s)).
Proof.
  intros s w oc t T Oc;unfold tb_weight_view,tq_weight_index,tq_term_channel;cbv zeta.
  set (taps:=tq_taps s) in *;set (u:=(taps-1-t mod taps)%nat).
  assert (U:(u<taps)%nat) by (unfold u;lia).
  set (r:=((t/taps)*tq_out_channels s+oc)%nat).
  replace ((r*taps+u) mod taps)%nat with u by (apply (Nat.mod_unique _ _ r);[exact U|lia]).
  replace ((r*taps+u)/taps)%nat with r by (apply (Nat.div_unique _ _ _ u);[exact U|lia]).
  replace (r/tq_out_channels s)%nat with (t/taps)%nat by (apply (Nat.div_unique _ _ _ oc);[exact Oc|unfold r;lia]).
  replace (r mod tq_out_channels s)%nat with oc by (apply (Nat.mod_unique _ _ (t/taps));[exact Oc|unfold r;lia]).
  reflexivity.
Qed.

Theorem tb_source_word_value : forall syntax pk s cfg context memory xview wview idx,
  tb_source_facts syntax pk s ->
  let r:=(idx/tq_out_plane s)%nat in
  tb_source_word syntax pk s cfg context memory xview wview idx=
  tq_source_chain s (tb_weight_view s (tc_view_words cfg context memory wview)) (tc_view_words cfg context memory xview)
    (r/tq_out_channels s) (r mod tq_out_channels s) (idx mod tq_out_plane s).
Proof.
  intros syntax pk s cfg context memory xview wview idx Facts r.
  pose proof (tb_facts_shape _ _ _ Facts) as Shape.
  pose proof (tq_out_plane_positive s Shape) as Lp;pose proof (tqs_oc _ Shape) as Oc.
  unfold tb_source_word,tb_event_word,tq_source_chain.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  fold r.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tg_fold_left_ext_in;intros acc t Member;apply in_seq in Member.
  unfold tb_event_step,tq_source_step,tc_view_words.
  assert (OcR:(r mod tq_out_channels s<tq_out_channels s)%nat) by (apply Nat.mod_upper_bound;lia).
  rewrite (tb_zweight_pack s (r mod tq_out_channels s) t (tq_taps_positive s Shape) OcR).
  rewrite (tb_weight_view_index s _ (r mod tq_out_channels s) t (tq_taps_positive s Shape) OcR).
  assert (J:(idx mod tq_out_plane s<tq_out_plane s)%nat) by (apply Nat.mod_upper_bound;lia).
  destruct (tb_zwindow_index syntax pk s (idx mod tq_out_plane s) t Facts J ltac:(lia)) as [Inside [_ Index]].
  rewrite Inside.
  destruct (tq_insideb s (idx mod tq_out_plane s) t) eqn:In;[|reflexivity].
  rewrite (Index eq_refl),(tq_input_index_batch s Shape (r/tq_out_channels s)).
  f_equal;f_equal;f_equal;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul;try reflexivity;lia.
Qed.
