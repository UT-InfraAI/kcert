(** * Verified composite printer for [cta.norm/groupnorm512] (KCert #1706 Wave 4) *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole
  AsyncBarrierKernel GroupNorm512Composite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Inductive gn512c_label : Type :=
| Gn512cAsyncSyncProved
| Gn512cLegacy.

Definition gn512c_gateb (prog : async_mlir_stmt) : bool :=
  gn512c_gate prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition gn512c_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body gn512c_slots gn512c_workers gn512c_plan async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition gn512c_try_body : option string :=
  let prog := gn512c_prog in
  if gn512c_gateb prog
  then Some (gn512c_print_body prog)
  else None.

Theorem gn512c_try_body_proved : forall text,
  gn512c_try_body = Some text ->
  text = gn512c_print_body gn512c_prog /\
  forall bo tc,
    bridge_safe (ring_st0g gn512c_slots gn512c_workers) (solo (bk_trace gn512c_workers bo tc gn512c_prog)) /\
    thread_settled (bk_trace gn512c_workers bo tc gn512c_prog).
Proof.
  intros text H.
  unfold gn512c_try_body in H.
  destruct (gn512c_gateb gn512c_prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold gn512c_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (gn512c_gate_one_role gn512c_prog Eg).
Qed.
