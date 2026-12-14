(** * Proved composite emission for [cta.norm/instance_norm] (KCert #1706 Wave 4)

    Routes [OrderedInstanceNormBinding] through [RowNormCompositePrinter.rnc_labelled_body]
    so [subgraphs.ml] and [worker.ml] can attribute [async-sync-proved] to
    [rin_bind_emit_proved] whenever the composite gate accepts the kernel. *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel RowNormComposite.
From Kcert.Emit Require Import RowNormCompositePrinter.
From Kcert.Core Require Import NativeKernelModule OrderedInstanceNormBinding.
Import ListNotations.
Open Scope string_scope.

Definition rin_labelled_native (binding : rin_binding) : rnc_label * string :=
  let rows := rin_rows binding in
  let steps := rin_steps (rin_bound_geometry binding) in
  match rnc_labelled_body rows steps with
  | (lbl, body) => (lbl, wgn_native_module rnp_entry (rnp_arguments rows steps) rows rnp_workers "" body)
  end.

Theorem rin_emit_proved : forall binding out,
  rin_labelled_native binding = (RncAsyncSyncProved, out) ->
  let rows := rin_rows binding in
  let steps := rin_steps (rin_bound_geometry binding) in
  let prog := rn_prog rows steps in
  out = wgn_native_module rnp_entry (rnp_arguments rows steps) rows rnp_workers ""
          (rnc_print_body prog) /\
  forall bo tc,
    bridge_safe (ring_st0g rn_slots rn_workers) (solo (bk_trace rn_workers bo tc prog)) /\
    thread_settled (bk_trace rn_workers bo tc prog).
Proof.
  intros binding out H rows steps prog.
  unfold rin_labelled_native in H. fold rows steps in H.
  destruct (rnc_labelled_body rows steps) as [lbl body] eqn:El.
  destruct lbl; [|discriminate].
  injection H as <-.
  destruct (rnc_labelled_body_proved rows steps body El) as [Hb Hsync].
  subst body. split; [reflexivity | exact Hsync].
Qed.

Theorem rin_bind_emit_proved : forall target stages binding out,
  rin_bind target stages = Some binding ->
  rin_labelled_native binding = (RncAsyncSyncProved, out) ->
  let rows := rin_rows binding in
  let steps := rin_steps (rin_bound_geometry binding) in
  let prog := rn_prog rows steps in
  out = wgn_native_module rnp_entry (rnp_arguments rows steps) rows rnp_workers ""
          (rnc_print_body prog) /\
  forall bo tc,
    bridge_safe (ring_st0g rn_slots rn_workers) (solo (bk_trace rn_workers bo tc prog)) /\
    thread_settled (bk_trace rn_workers bo tc prog).
Proof.
  intros target stages binding out _ H.
  exact (rin_emit_proved binding out H).
Qed.
