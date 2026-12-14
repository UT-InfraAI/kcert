(** The source word of each output, as the machine model's declared chain
    [gt_chain] over the caller's initial A and B words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.ir Require Import Scalar ExecutionOutcome RuntimeBinding RuntimeMemory FloatingBits.
From Kcert.Spec.machine Require Import ByteMemory LaunchContext Memref.
From Kcert.Spec.machine Require Import OrderedTileGemm.
From Kcert.Analyses.tf32mma Require Import Tf32SourceTemplate Tf32SourceFold Tf32SourceIteration Tf32SourceKernel Tf32SourceValues.
From Kcert.Analyses.ordered_gemm Require Import GemmSourceTemplate GemmSourceIteration GemmSourcePrefix GemmSourceEvent GemmSourceKernel.
Import ListNotations.
Open Scope Z_scope.

(** The machine shape of a checked source. *)
Definition gm_machine_shape f arith (d:gm_dims) mask rows_cap : gt_shape :=
  {|gt_rows_cap:=rows_cap;gt_columns:=gmd_columns d;gt_pitch:=gmd_pitch d;gt_arith:=arith;gt_operands:=gm_layout f d;
    gt_mask:=mask|}.

(** The batch of a checked form: rows per batch are positive exactly when batched. *)
Definition gm_batch_consistent f (d:gm_dims) :=
  (gf_batched f=true -> (0<gmd_brows d)%nat) /\ (gf_batched f=false -> gmd_brows d=0%nat).

(** The source word is the machine's declared word: the chain, masked by the
    source's predicate (#425). *)
Theorem gm_source_word_value : forall f arith syntax d rows_cap cfg context memory aview bview kact idx,
  (0<gmd_columns d)%nat -> gm_batch_consistent f d ->
  gm_source_word f arith syntax d cfg context memory aview bview (Z.of_nat kact) idx=
  gt_output (gm_machine_shape f arith d (gm_mask_of syntax) rows_cap) (tc_view_words cfg context memory aview)
    (tc_view_words cfg context memory bview) kact (idx/gmd_columns d) (idx mod gmd_columns d).
Proof.
  intros f arith syntax d rows_cap cfg context memory aview bview kact idx N [Batched Unbatched].
  unfold gm_source_word,gm_masked_word,gt_output;cbv zeta.
  rewrite <-Nat2Z.inj_div,<-Nat2Z.inj_mod,gm_keep_z_nat;cbn [gt_mask gm_machine_shape].
  destruct (gt_keepb (gm_mask_of syntax) _ _);[|reflexivity].
  unfold gm_event_word,gt_chain.
  change 0 with (Z.of_nat 0) at 1;rewrite tc_zfold_seq,Nat2Z.id.
  apply tc_fold_left_ext;intros acc t.
  unfold gm_event_step,tc_view_words;cbn [gm_machine_shape gt_pitch gt_columns].
  rewrite gm_word_step_shape;cbn [gt_arith gm_machine_shape].
  set (r:=(idx/gmd_columns d)%nat);set (c:=(idx mod gmd_columns d)%nat).
  f_equal;f_equal.
  - unfold gm_a_word,gm_abase,gt_a_index;
      cbn [gt_operands gm_layout gt_a_transposed gt_a_batched gt_a_batch_stride gt_batch_rows gt_pitch gm_machine_shape].
    destruct (gf_at f),(gf_ab f);try lia;
      rewrite ?Nat2Z.inj_add,?Nat2Z.inj_mul,?Nat2Z.inj_div,?Nat2Z.inj_mod;lia.
  - unfold gm_b_word,gm_b_inner,gt_b_index,gt_b_inner;
      cbn [gt_operands gm_layout gt_b_transposed gt_b_pitch gt_batch_rows gt_batch_stride gt_columns gm_machine_shape].
    destruct (gf_batched f).
    + specialize (Batched eq_refl);destruct (gmd_brows d) as [|rb] eqn:Rows;[lia|].
      rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Nat2Z.inj_div.
      destruct (gf_bt f);lia.
    + specialize (Unbatched eq_refl);rewrite Unbatched.
      destruct (gf_bt f);lia.
Qed.
