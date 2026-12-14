(** * Verified composite printer for [cta.norm/instance_norm] (KCert #1706 Wave 4)

    Prints the [RowNormComposite] async-sync-proved body when [rnc_gateb]
    accepts it, and refuses (empty text with [RncLegacy]) otherwise.
    [rnc_labelled_body_proved] links the [RncAsyncSyncProved] label to
    [bridge_safe /\ thread_settled] on [rn_prog rows steps] for every branch
    and trip-count oracle. *)

From Stdlib Require Import Strings.String Lists.List Bool.Bool ZArith.ZArith.
From Kcert.Spec.ir Require Import FloatingMode FloatingValue FloatingConversions.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncKernelExt AsyncRingOneRole AsyncBarrierKernel RowNormComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Definition rnp_entry := "ordered_instance_norm".
Definition rnp_workers := 256%nat.
Definition rnp_max_steps := 32%nat.
Definition rnp_width steps := (rnp_workers * steps)%nat.
Definition rnp_count_word steps :=
  floating_compute_from_integer Binary32 NearestEven (normalized_natural_integer (rnp_width steps)).
Definition rnp_shared_bytes := (4 * (rnp_workers + 2))%nat.
Definition rnp_buffer_type rows steps :=
  "memref<" ++ normalized_decimal (Z.of_nat (rows * rnp_width steps)) ++ "xf32>".
Definition rnp_bias_type steps :=
  "memref<" ++ normalized_decimal (Z.of_nat (rnp_width steps)) ++ "xf32>".
Definition rnp_arguments rows steps :=
  [normalized_ssa 0 ++ ": " ++ rnp_buffer_type rows steps;
   normalized_ssa 1 ++ ": " ++ rnp_bias_type steps;
   normalized_ssa 2 ++ ": " ++ rnp_buffer_type rows steps;
   normalized_ssa 3 ++ ": " ++ rnp_buffer_type rows steps;
   normalized_ssa 4 ++ ": index"].

Inductive rnc_label : Type :=
| RncAsyncSyncProved
| RncLegacy.

Definition rnc_gateb (rows steps : nat) (prog : async_mlir_stmt) : bool :=
  rn_gate rows steps prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition rnc_print_body (prog : async_mlir_stmt) : string :=
  bk_print_body rn_slots rn_workers rn_plan async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline.

Definition rnc_labelled_body (rows steps : nat) : rnc_label * string :=
  let prog := rn_prog rows steps in
  if rnc_gateb rows steps prog
  then (RncAsyncSyncProved, rnc_print_body prog)
  else (RncLegacy, "").

Theorem rnc_labelled_body_proved : forall rows steps text,
  rnc_labelled_body rows steps = (RncAsyncSyncProved, text) ->
  let prog := rn_prog rows steps in
  text = rnc_print_body prog /\
  forall bo tc,
    bridge_safe (ring_st0g rn_slots rn_workers) (solo (bk_trace rn_workers bo tc prog)) /\
    thread_settled (bk_trace rn_workers bo tc prog).
Proof.
  intros rows steps text H.
  unfold rnc_labelled_body in H.
  set (prog := rn_prog rows steps) in *.
  destruct (rnc_gateb rows steps prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold rnc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (rn_gate_one_role rows steps prog Eg).
Qed.
