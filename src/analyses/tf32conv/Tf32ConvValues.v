(** The source word of each output of the TF32 convolution source, as the machine model's declared
    word [tg_source_value] (the chain of the inside terms, then the bias epilogue) over the caller's
    initial input, weight and bias words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction Tf32ConvContraction.
From Kcert.Analyses.warpfold Require Import WarpFoldSyntax.
From Kcert.Analyses.tf32mma Require Import Tf32SourceFold Tf32SourceIteration Tf32SourceValues.
From Kcert.Analyses.tf32conv Require Import Tf32ConvTemplate Tf32ConvFacts Tf32ConvShape Tf32ConvWindow Tf32ConvBody Tf32ConvEvent
 Tf32ConvKernel.
Import ListNotations.
Open Scope Z_scope.

Lemma tg_fold_left_ext_in : forall (A B:Type) (f g:A->B->A) l a,(forall a b,In b l -> f a b=g a b) ->
  fold_left f l a=fold_left g l a.
Proof.
  intros A B f g l;induction l as [|h l IH];intros a Same;cbn;[reflexivity|].
  rewrite Same by (left;reflexivity);apply IH;intros;apply Same;right;assumption.
Qed.

(** The source's weight address of channel [oc] and term [t] is [tg_weight_index]. *)
Lemma tg_zweight_index : forall s oc t,(0<tg_taps s)%nat ->
  Z.of_nat oc*Z.of_nat (if tg_weight_flipped s then tg_taps s else tg_terms s)+tg_zweight s (Z.of_nat t)=
  Z.of_nat (tg_weight_index s oc t).
Proof.
  intros s oc t T;unfold tg_zweight,tg_weight_index,tg_term_channel;cbv zeta.
  destruct (tg_weight_flipped s);[|lia].
  set (taps:=tg_taps s) in *.
  pose proof (Nat.div_mod t taps ltac:(lia)) as D;pose proof (Nat.mod_upper_bound t taps ltac:(lia)) as M.
  replace (Z.of_nat t/Z.of_nat taps) with (Z.of_nat (t/taps)%nat) by (rewrite Nat2Z.inj_div;reflexivity).
  replace (Z.of_nat t mod Z.of_nat taps) with (Z.of_nat (t mod taps)%nat) by (rewrite Nat2Z.inj_mod;reflexivity).
  set (q:=(t/taps)%nat) in *;set (r:=(t mod taps)%nat) in *.
  rewrite tg_flip_mod by lia.
  nia.
Qed.

Theorem tg_source_word_value : forall syntax ids s cfg context memory xview wview bview idx,
  tg_source_facts syntax ids s ->
  let r:=(idx/tg_out_plane s)%nat in
  tg_source_word ids s cfg context memory xview wview bview idx=
  tg_source_value s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
    (tc_view_words cfg context memory bview) (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s).
Proof.
  intros syntax ids s cfg context memory xview wview bview idx Facts r.
  pose proof (tg_shape_validb_facts _ (tgf_shape _ _ _ Facts)) as Shape.
  pose proof (tg_out_plane_positive s Shape) as Lp;pose proof (tgs_oc _ Shape) as Oc.
  unfold tg_source_word,tg_event_word,tg_event_chain,tg_source_value,tg_epilogue,tg_source_chain.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  fold r.
  assert (Chain:tc_zfold (tg_event_step ids s cfg context memory xview wview (Z.of_nat (r/tg_out_channels s)*
      Z.of_nat (tg_in_channels s*tg_plane s))
      (Z.of_nat (r mod tg_out_channels s)*Z.of_nat (if tg_weight_flipped s then tg_taps s else tg_terms s))
      (Z.of_nat (idx mod tg_out_plane s))) 0 (Z.to_nat (Z.of_nat (tg_terms s))) 0=
    fold_left (tg_source_step s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
      (r/tg_out_channels s) (r mod tg_out_channels s) (idx mod tg_out_plane s)) (seq 0 (tg_terms s)) 0).
  { change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
    apply tg_fold_left_ext_in;intros acc t Member;apply in_seq in Member.
    unfold tg_event_step,tg_source_step,tc_view_words.
    rewrite (tg_zweight_index s (r mod tg_out_channels s) t (tg_taps_positive s Shape)).
    assert (J:(idx mod tg_out_plane s<tg_out_plane s)%nat) by (apply Nat.mod_upper_bound;lia).
    destruct (tg_zwindow_index syntax ids s (idx mod tg_out_plane s) t Facts J ltac:(lia)) as [Inside [_ Index]].
    rewrite Inside.
    destruct (tg_insideb s (idx mod tg_out_plane s) t) eqn:In;[|reflexivity].
    rewrite (Index eq_refl),(tg_input_index_batch s Shape (r/tg_out_channels s)).
    f_equal;f_equal;f_equal;rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul;try reflexivity;lia. }
  rewrite Chain.
  destruct (tg_bias s);[|reflexivity].
  unfold tc_view_words at 3;reflexivity.
Qed.
