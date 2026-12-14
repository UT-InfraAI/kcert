(** Publication of the ordered dot accumulator through its exact epilogue.
    The dot log is an abstract account of register results. Its projection
    has the same keys and carries the only caller-visible output words. *)
From Stdlib Require Import Lists.List ZArith.ZArith Arith.PeanoNat Lia.
From Kcert.Spec.machine Require Import OrderedTileGemm OrderedTileConv.
From Kcert.Analyses.ordered_gemm Require Import OrderedTileGeometry OrderedTileRuns.
From Kcert.Analyses.ordered_conv Require Import ConvMachine ConvEpilogueRecipe.
Import ListNotations.

Definition ce_publish_log shape kind (bias:nat->Z) log : list (nat*Z) :=
  map (fun entry=>let '(index,acc):=entry in
    (index,ce_kind_word kind acc (bias ((index/oc_out_plane shape) mod oc_out_channels shape)))) log.

Lemma ce_publish_keys : forall shape kind bias log,
  map fst (ce_publish_log shape kind bias log)=map fst log.
Proof.
  intros shape kind bias log;unfold ce_publish_log.
  induction log as [|[index word] rest IH];cbn;[reflexivity|f_equal;exact IH].
Qed.

Lemma ce_publish_lookup : forall shape kind bias log index,
  gt_log_word (ce_publish_log shape kind bias log) index=
  option_map (fun acc=>ce_kind_word kind acc (bias ((index/oc_out_plane shape) mod oc_out_channels shape)))
    (gt_log_word log index).
Proof.
  intros shape kind bias log index;induction log as [|[written word] rest IH];cbn;[reflexivity|].
  destruct (Nat.eqb_spec written index) as [->|_];[reflexivity|exact IH].
Qed.

Theorem ce_finished_publication_exact : forall shape tile cap weight input bias kind rows actions state,
  gt_geometry (oc_gemm_shape shape cap) tile -> rows<=cap -> 0<oc_out_channels shape ->
  oc_run shape tile cap weight input rows actions gt_initial state ->
  gt_finished (oc_gemm_shape shape cap) tile state ->
  let log:=ce_publish_log shape kind bias (gt_log state) in
  NoDup (map fst log) /\
  (forall index word,In (index,word) log -> index<rows*oc_out_plane shape) /\
  (forall r p,r<rows -> p<oc_out_plane shape ->
    gt_log_word log (r*oc_out_plane shape+p)=
      Some (ce_kind_word kind (oc_chain shape weight input r p) (bias (r mod oc_out_channels shape)))).
Proof.
  intros shape tile cap weight input bias kind rows actions state Geometry Rows Channels Run Finished log.
  destruct (gt_finished_outputs_exact (oc_gemm_shape shape cap) tile weight (oc_im2col shape input)
    rows (oc_terms shape) Geometry Rows actions state Run Finished) as [Distinct [Active Word]].
  unfold log;rewrite ce_publish_keys;split;[exact Distinct|split].
  - intros index word Member;unfold ce_publish_log in Member.
    apply in_map_iff in Member as [[written acc] [Equal Old]].
    injection Equal as <- _;exact (Active _ _ Old).
  - intros r p R P;rewrite ce_publish_lookup.
    change (gt_log_word (gt_log state) (r*oc_out_plane shape+p)) with
      (gt_log_word (gt_log state) (r*gt_columns (oc_gemm_shape shape cap)+p)).
    rewrite (Word r p R P),oc_gemm_output by assumption.
    assert (Row:(r*oc_out_plane shape+p)/oc_out_plane shape=r)
      by (symmetry;apply Nat.div_unique with (r:=p);lia).
    rewrite Row;reflexivity.
Qed.
