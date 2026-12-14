(** * Verified composite printer for [attention.fused_online_sdpa] (KCert #1706 Wave 4)

    Covers all five variants ([strict], [tf32_qk], [tf32_mma], [strict_warp],
    [tf32_mma_pruned]) across dense, causal, scaled, packed-K, and GPT
    pitched-mask configurations. Prints the [FusedSdpaComposite] async-sync-proved
    module when [sdpc_gateb] accepts it, and refuses (empty text with [SdpcLegacy])
    otherwise. *)

From Stdlib Require Import Strings.String Lists.List ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import NvvmOps AsyncRingOneRole AsyncBarrierKernel FusedSdpaComposite.
From Kcert.Emit Require Import NormalizedPrinter AsyncKernelExtPrinter.
Import ListNotations.
Open Scope string_scope.

Definition sdpa_mem (extent : Z) : string :=
  "memref<" ++ normalized_decimal extent ++ "xf32>".

Inductive sdpc_label : Type :=
| SdpcAsyncSyncProved
| SdpcLegacy.

Definition sdpc_gateb (pairs length dim : Z) (check_mask warp : bool) (prog : async_mlir_stmt) : bool :=
  sdpa_gate pairs length dim check_mask warp prog &&
  async_prims_renderb prog &&
  async_acc_types_renderb prog &&
  async_memref_texts_okb prog.

Definition sdpc_print_module (pairs length dim : Z) (check_mask warp : bool) (prog : async_mlir_stmt) : string :=
  let mem := sdpa_mem (pairs * length * dim)%Z in
  let dim_n := Z.to_nat dim in
  let args :=
    "%v0: " ++ mem ++ ", %v1: " ++ mem ++ ", %v2: " ++ mem ++ ", %v3: " ++ mem ++ ", %v4: index" ++
    (if check_mask then ", %v5: memref<523776xf32>" else "") in
  "module attributes {gpu.container_module} {" ++ normalized_newline ++
  "  gpu.module @device {" ++ normalized_newline ++
  "    gpu.func @fused_online_sdpa(" ++ args ++ ") kernel {" ++ normalized_newline ++
  bk_print_body (sdpa_slots warp) sdpa_workers (sdpa_plan warp dim_n) async_prim_render normalized_print_type
    "      " prog ++
  "      gpu.return" ++ normalized_newline ++
  "    }" ++ normalized_newline ++
  "  }" ++ normalized_newline ++
  "}" ++ normalized_newline.

Definition sdpc_labelled_text (pairs length dim : Z) (scale : option Z)
    (causal packed_k round_qk use_mma check_mask prune : bool) : sdpc_label * string :=
  let warp := orb use_mma prune in
  let prog := sdpa_prog pairs length dim scale causal packed_k round_qk use_mma check_mask prune in
  if sdpc_gateb pairs length dim check_mask warp prog
  then (SdpcAsyncSyncProved, sdpc_print_module pairs length dim check_mask warp prog)
  else (SdpcLegacy, "").

Theorem sdpc_labelled_text_proved : forall pairs length dim scale causal packed_k round_qk use_mma check_mask prune text,
  sdpc_labelled_text pairs length dim scale causal packed_k round_qk use_mma check_mask prune =
    (SdpcAsyncSyncProved, text) ->
  let warp := orb use_mma prune in
  let prog := sdpa_prog pairs length dim scale causal packed_k round_qk use_mma check_mask prune in
  text = sdpc_print_module pairs length dim check_mask warp prog /\
  forall bo tc,
    bridge_safe (ring_st0g (sdpa_slots warp) sdpa_workers) (solo (bk_trace sdpa_workers bo tc prog)) /\
    thread_settled (bk_trace sdpa_workers bo tc prog).
Proof.
  intros pairs length dim scale causal packed_k round_qk use_mma check_mask prune text H.
  unfold sdpc_labelled_text in H.
  set (warp := orb use_mma prune) in *.
  set (prog := sdpa_prog pairs length dim scale causal packed_k round_qk use_mma check_mask prune) in *.
  destruct (sdpc_gateb pairs length dim check_mask warp prog) eqn:Eg; [|discriminate].
  injection H as <-. split; [reflexivity|].
  unfold sdpc_gateb in Eg. do 3 (apply andb_prop in Eg as [Eg _]).
  exact (sdpa_gate_one_role pairs length dim check_mask warp prog Eg).
Qed.
