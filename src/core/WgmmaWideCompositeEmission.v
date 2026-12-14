(** * The Wide Pointwise [wgmma] Composite Emission Wrapper (KCert #1706 Wave 3 Slice 4)

    Labelled emission wrapper for [core/WgmmaWidePointwiseFusion.v] ([wide_pointwise]):
    - [WwcAsyncSyncProved]: emitted via [emit/WgmmaWideCompositePrinter.v] and proved
      [bridge_safe /\ thread_phased] via [WgmmaWideCompositePrinter.wwc_emit_pointwise_proved];
    - [WwcLegacy]: fallback identical to [WgmmaWidePointwiseFusion.gfw_native]. *)
From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool Arith.PeanoNat.
From Kcert.Spec.machine Require Import EpochState EpochStep OrderedTileGemm.
From Kcert.Spec.target Require Import PtxEpochSched PtxMbarPhases PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps TwoRingDef AsyncWgmmaTwoRingKernel WgmmaWideComposite.
From Kcert.Emit Require Import WgmmaWideGemmPrinter WgmmaWideCompositePrinter.
From Kcert.Core Require Import WgmmaWidePointwiseFusion WgmmaClusterRneCompositeEmission.
Import ListNotations.
Open Scope string_scope.

Inductive wwc_label := WwcAsyncSyncProved | WwcLegacy.

Definition gfw_labelled_native (plan : gfw_plan) : wwc_label * option string :=
  let wide := gfw_rebind (gfw_gemm plan) in
  let reads := wcr_read_extents (gfw_reads plan) in
  match wwc_emit_pointwise gfw_entry wide reads (gfw_tail plan) with
  | Some text => (WwcAsyncSyncProved, Some text)
  | None => (WwcLegacy, None)
  end.

Theorem gfw_labelled_native_proved : forall plan text,
  gfw_labelled_native plan = (WwcAsyncSyncProved, Some text) ->
  exists c,
    wwc_clustered c = false /\
    wwc_gateb c (wwc_kernel c) = true /\
    (forall bo tc T C, (1 <= C)%nat ->
      bridge_safe (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c)) /\
      thread_phased (tr_st0 (wwc_tp c)) (wwc_trace c bo tc T C (wwc_kernel c))).
Proof.
  intros plan text H; unfold gfw_labelled_native in H.
  destruct (wwc_emit_pointwise _ _ _ _) as [t|] eqn:E; [|discriminate].
  injection H as <-; exact (wwc_emit_pointwise_proved _ _ _ _ _ E).
Qed.

Theorem gfw_labelled_native_legacy_fallback : forall plan text_opt,
  gfw_labelled_native plan = (WwcLegacy, text_opt) ->
  text_opt = None.
Proof.
  intros plan text_opt H; unfold gfw_labelled_native in H.
  destruct (wwc_emit_pointwise _ _ _ _); [discriminate|].
  injection H as ->; reflexivity.
Qed.
