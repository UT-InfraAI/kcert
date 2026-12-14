(** * Proved composite emission for [cta.norm/groupnorm512] (KCert #1706 Wave 4) *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel GroupNorm512Composite.
From Kcert.Emit Require Import GroupNorm512CompositePrinter.
From Kcert.Core Require Import NativeKernelModule WgmmaOrderedGroupNorm512.
Import ListNotations.
Open Scope string_scope.

Definition gn512c_labelled_native : gn512c_label * string :=
  match gn512c_try_body with
  | Some body =>
      (Gn512cAsyncSyncProved,
       wgn_native_module gn512_entry gn512_parameters gn512_groups gn512_threads "" body)
  | None => (Gn512cLegacy, "")
  end.

Theorem gn512c_emit_proved : forall out,
  gn512c_labelled_native = (Gn512cAsyncSyncProved, out) ->
  out = wgn_native_module gn512_entry gn512_parameters gn512_groups gn512_threads ""
          (gn512c_print_body gn512c_prog) /\
  forall bo tc,
    bridge_safe (ring_st0g gn512c_slots gn512c_workers) (solo (bk_trace gn512c_workers bo tc gn512c_prog)) /\
    thread_settled (bk_trace gn512c_workers bo tc gn512c_prog).
Proof.
  intros out H.
  unfold gn512c_labelled_native in H.
  destruct gn512c_try_body as [body|] eqn:Et; [|discriminate].
  injection H as <-.
  destruct (gn512c_try_body_proved body Et) as [Hb Hsync].
  subst body. split; [reflexivity | exact Hsync].
Qed.

Theorem gn512c_bind_emit_proved : forall target gemm mean_p mean var_p variance output plan out,
  gn512_bind target gemm mean_p mean var_p variance output = Some plan ->
  gn512c_labelled_native = (Gn512cAsyncSyncProved, out) ->
  out = wgn_native_module gn512_entry gn512_parameters gn512_groups gn512_threads ""
          (gn512c_print_body gn512c_prog) /\
  forall bo tc,
    bridge_safe (ring_st0g gn512c_slots gn512c_workers) (solo (bk_trace gn512c_workers bo tc gn512c_prog)) /\
    thread_settled (bk_trace gn512c_workers bo tc gn512c_prog).
Proof.
  intros target gemm mean_p mean var_p variance output plan out _ H.
  exact (gn512c_emit_proved out H).
Qed.
