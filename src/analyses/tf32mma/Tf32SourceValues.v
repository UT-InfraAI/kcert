(** The source word of each output, as the machine model's declared chain
    [tc_source_value] over the caller's initial input and weight words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.machine Require Import Tf32MmaContraction.
From Kcert.Analyses.tf32mma Require Import Tf32SourceFold Tf32SourceIteration Tf32SourceEvent Tf32SourceKernel.
Import ListNotations.
Open Scope Z_scope.

(** The caller's initial word at element [i] of a view. *)
Definition tc_view_words cfg context memory view (i:nat) := tc_load_word cfg context memory view (Z.of_nat i).

Lemma tc_load_word_valid : forall cfg context memory view index,
  floating_raw_valid Binary32 (tc_load_word cfg context memory view index).
Proof.
  intros cfg context memory view index.
  destruct (eval_runtime_memref_load Index64 cfg (execution_access_context context) memory
    (FloatingMemrefBinding Binary32 view) [Bits Index index]) as [value| | | |] eqn:Load.
  1:exact (proj2 (tc_floating_load_word _ _ _ _ _ _ Load)).
  all:unfold tc_load_word;rewrite Load;unfold floating_raw_valid;cbn;lia.
Qed.

Lemma tc_fold_left_ext : forall (A B:Type) (f g:A->B->A) l a,(forall a b,f a b=g a b) -> fold_left f l a=fold_left g l a.
Proof. intros A B f g l;induction l as [|h l IH];intros a Same;cbn;[reflexivity|rewrite Same;apply IH,Same]. Qed.

Theorem tc_source_word_value : forall s cfg context memory xview wview idx,
  (0<tc_out_channels s)%nat -> (0<tc_out_length s)%nat ->
  let r:=(idx/tc_out_length s)%nat in
  tc_source_word s cfg context memory xview wview idx=
  tc_source_value s (tc_view_words cfg context memory wview) (tc_view_words cfg context memory xview)
    (r/tc_out_channels s) (r mod tc_out_channels s) (idx mod tc_out_length s).
Proof.
  intros s cfg context memory xview wview idx OC LOUT r.
  unfold tc_source_word,tc_event_word,tc_source_value.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,<-Nat2Z.inj_div,<-Nat2Z.inj_mod.
  fold r.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tc_fold_left_ext;intros acc t.
  unfold tc_event_step,tc_source_step,tc_view_words,tc_input_index,tc_terms.
  pose proof (Nat.mod_upper_bound t (tc_kernel s)) as _.
  destruct (Nat.eq_dec (tc_kernel s) 0) as [K|K].
  - rewrite K;cbn [Nat.div Nat.modulo];rewrite Z.div_0_r,Z.mod_0_r.
    f_equal;f_equal;f_equal;lia.
  - rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod.
    f_equal;f_equal;f_equal;lia.
Qed.
