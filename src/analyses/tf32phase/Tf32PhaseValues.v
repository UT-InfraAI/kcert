(** The source word of each output of the TF32 phase-convolution source (#442), as the machine
    model's declared word [tq_source_chain] (the chain of the present terms) over the caller's
    initial input and weight words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction Tf32PhaseConvContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceFold Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvBody Tf32ConvValues.
From Kcert.Analyses.tf32phase Require Import Tf32PhaseTemplate Tf32PhaseFacts Tf32PhaseShape Tf32PhaseWindow Tf32PhaseBody
 Tf32PhaseEvent Tf32PhaseKernel.
Import ListNotations.
Open Scope Z_scope.

(** The source's weight address of channel [oc] and term [t] is [tq_weight_index]. *)
Lemma tq_zweight_index : forall s oc t,(0<tq_taps s)%nat ->
  Z.of_nat oc*Z.of_nat (tq_taps s)+tq_zweight s (Z.of_nat t)=Z.of_nat (tq_weight_index s oc t).
Proof.
  intros s oc t T;unfold tq_zweight,tq_weight_index,tq_term_channel;cbv zeta.
  set (taps:=tq_taps s) in *.
  pose proof (Nat.div_mod t taps ltac:(lia)) as D;pose proof (Nat.mod_upper_bound t taps ltac:(lia)) as M.
  replace (Z.of_nat t/Z.of_nat taps) with (Z.of_nat (t/taps)%nat) by (rewrite Nat2Z.inj_div;reflexivity).
  replace (Z.of_nat t mod Z.of_nat taps) with (Z.of_nat (t mod taps)%nat) by (rewrite Nat2Z.inj_mod;reflexivity).
  set (q:=(t/taps)%nat) in *;set (r:=(t mod taps)%nat) in *.
  rewrite tg_flip_mod by lia.
  nia.
Qed.

Theorem tq_source_word_value : forall syntax ids s cfg context memory xview wview idx,
  tq_source_facts syntax ids s ->
  let r:=(idx/tq_out_plane s)%nat in
  tq_source_word syntax ids s cfg context memory xview wview idx=
  tq_source_chain s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
    (r/tq_out_channels s) (r mod tq_out_channels s) (idx mod tq_out_plane s).
Proof.
  intros syntax ids s cfg context memory xview wview idx Facts r.
  pose proof (tq_shape_validb_facts _ (tqf_shape _ _ _ Facts)) as Shape.
  pose proof (tq_out_plane_positive s Shape) as Lp;pose proof (tqs_oc _ Shape) as Oc.
  unfold tq_source_word,tq_event_word,tq_source_chain.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  fold r.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tg_fold_left_ext_in;intros acc t Member;apply in_seq in Member.
  unfold tq_event_step,tq_source_step,tc_view_words.
  rewrite (tq_zweight_index s (r mod tq_out_channels s) t (tq_taps_positive s Shape)).
  assert (J:(idx mod tq_out_plane s<tq_out_plane s)%nat) by (apply Nat.mod_upper_bound;lia).
  destruct (tq_zwindow_index syntax ids s (idx mod tq_out_plane s) t Facts J ltac:(lia)) as [Inside [_ Index]].
  rewrite Inside.
  destruct (tq_insideb s (idx mod tq_out_plane s) t) eqn:In;[|reflexivity].
  rewrite (Index eq_refl),(tq_input_index_batch s Shape (r/tq_out_channels s)).
  f_equal;f_equal;f_equal;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul;try reflexivity;lia.
Qed.
