(** * Verified composite printer for [cta.stable_row/pooled_max] (KCert #1706 Wave 4) *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.ordered_gemm Require Import StableRowSyntax.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel PooledRowMaxComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Inductive prmc_label : Type :=
| PrmcAsyncSyncProved
| PrmcLegacy.

Definition prmc_gateb (rows : nat) (prog : async_mlir_stmt) : bool :=
  prmc_gate rows prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition prmc_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body prmc_slots prmc_workers prmc_plan async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition prmc_try_body (rows mat_id bias_id : nat) (term_prog post_prog : stable_program)
    : option string :=
  match prmc_prog_opt rows mat_id bias_id term_prog post_prog with
  | Some prog =>
      if prmc_gateb rows prog then Some (prmc_print_body prog) else None
  | None => None
  end.

Theorem prmc_try_body_proved : forall rows mat_id bias_id term_prog post_prog text,
  prmc_try_body rows mat_id bias_id term_prog post_prog = Some text ->
  exists prog,
    prmc_prog_opt rows mat_id bias_id term_prog post_prog = Some prog /\
    text = prmc_print_body prog /\
    forall bo tc,
      bridge_safe (ring_st0g prmc_slots prmc_workers) (solo (bk_trace prmc_workers bo tc prog)) /\
      thread_settled (bk_trace prmc_workers bo tc prog).
Proof.
  intros rows mat_id bias_id term_prog post_prog text H.
  unfold prmc_try_body in H.
  set (po := prmc_prog_opt rows mat_id bias_id term_prog post_prog) in *.
  destruct po as [prog|] eqn:Ep; [|discriminate].
  destruct (prmc_gateb rows prog) eqn:Eg; [|discriminate].
  injection H as <-. exists prog. split; [reflexivity|]. split; [reflexivity|].
  unfold prmc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (prmc_gate_one_role rows prog Eg).
Qed.
