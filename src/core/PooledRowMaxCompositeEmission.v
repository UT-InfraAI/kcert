(** * Proved composite emission for [cta.stable_row/pooled_max] (KCert #1706 Wave 4) *)

From Stdlib Require Import Lists.List Strings.String Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel PooledRowMaxComposite.
From Kcert.Emit Require Import PooledRowMaxCompositePrinter NormalizedPrinter.
From Kcert.Core Require Import NativeKernelModule WgmmaStableRowSource WgmmaStableRowEmission WgmmaPooledRowMax.
Import ListNotations.
Open Scope string_scope.

Definition prmc_arguments_sig (rows : nat) : list string :=
  [normalized_ssa 0 ++ ": " ++ prm_type (rows * prm_width);
   normalized_ssa 1 ++ ": " ++ prm_type prm_width;
   normalized_ssa 2 ++ ": " ++ prm_type rows;
   normalized_ssa 3 ++ ": index"].

Definition prmc_labelled_native (plan : prm_plan) : option (prmc_label * string) :=
  let rows := prm_capacity plan in
  match prmc_try_body rows (prm_matrix plan) (prm_bias plan)
          (srb_fold_term (prm_pool plan)) (srb_fold_post (prm_pool plan)) with
  | Some body =>
      Some (PrmcAsyncSyncProved,
            wgn_native_module prm_entry (prmc_arguments_sig rows) rows prm_threads "" body)
  | None => None
  end.

Theorem prmc_emit_proved : forall plan out,
  prmc_labelled_native plan = Some (PrmcAsyncSyncProved, out) ->
  let rows := prm_capacity plan in
  exists prog,
    prmc_prog_opt rows (prm_matrix plan) (prm_bias plan)
      (srb_fold_term (prm_pool plan)) (srb_fold_post (prm_pool plan)) = Some prog /\
    out = wgn_native_module prm_entry (prmc_arguments_sig rows) rows prm_threads ""
            (prmc_print_body prog) /\
    forall bo tc,
      bridge_safe (ring_st0g prmc_slots prmc_workers) (solo (bk_trace prmc_workers bo tc prog)) /\
      thread_settled (bk_trace prmc_workers bo tc prog).
Proof.
  intros plan out H rows.
  unfold prmc_labelled_native in H. fold rows in H.
  destruct (prmc_try_body rows (prm_matrix plan) (prm_bias plan)
              (srb_fold_term (prm_pool plan)) (srb_fold_post (prm_pool plan))) as [body|] eqn:Et.
  - injection H as <-.
    destruct (prmc_try_body_proved _ _ _ _ _ body Et) as (prog & Hp & Hb & Hsync).
    subst body. exists prog. split; [exact Hp | split; [reflexivity | exact Hsync]].
  - discriminate.
Qed.

Theorem prmc_bind_emit_proved : forall target gemm pool maximum powers normals grid plan out,
  prm_bind target gemm pool maximum powers normals grid = Some plan ->
  prmc_labelled_native plan = Some (PrmcAsyncSyncProved, out) ->
  let rows := prm_capacity plan in
  exists prog,
    prmc_prog_opt rows (prm_matrix plan) (prm_bias plan)
      (srb_fold_term (prm_pool plan)) (srb_fold_post (prm_pool plan)) = Some prog /\
    out = wgn_native_module prm_entry (prmc_arguments_sig rows) rows prm_threads ""
            (prmc_print_body prog) /\
    forall bo tc,
      bridge_safe (ring_st0g prmc_slots prmc_workers) (solo (bk_trace prmc_workers bo tc prog)) /\
      thread_settled (bk_trace prmc_workers bo tc prog).
Proof.
  intros target gemm pool maximum powers normals grid plan out _ H.
  exact (prmc_emit_proved plan out H).
Qed.
