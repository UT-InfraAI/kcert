(** * Proved composite emission for [attention.fused_online_sdpa] (KCert #1706 Wave 4)

    Routes all five variants of [attention.fused_online_sdpa] ([strict],
    [tf32_qk], [tf32_mma], [strict_warp], [tf32_mma_pruned]) across 4-stage
    materialized, 6-stage GPT pitched-mask, and 1-stage scalar bindings through
    [FusedSdpaCompositePrinter.sdpc_labelled_text], enabling [async-sync-proved]
    attribution in [subgraphs.ml] and [worker.ml]. *)

From Stdlib Require Import Lists.List Strings.String ZArith.ZArith Bool.Bool.
From Kcert.Spec.machine Require Import EpochState EpochStep.
From Kcert.Spec.target Require Import PtxEpochSched PtxEpochBridge.
From Kcert.Analyses.staged Require Import AsyncRingOneRole AsyncBarrierKernel FusedSdpaComposite.
From Kcert.Emit Require Import FusedSdpaCompositePrinter.
From Kcert.Core Require Import FusedSdpaBinding.
Import ListNotations.
Open Scope string_scope.

Definition sdpa_labelled_emission (round_qk use_mma : bool) (p : sdpa_plan) : sdpc_label * string :=
  sdpc_labelled_text (sdpa_pairs p) (sdpa_length p) (sdpa_dim p) None false true
    (orb round_qk use_mma) use_mma false false.

Definition sdpa_scalar_labelled_emission (round_qk use_mma : bool) (p : sdpa_scalar_plan) : sdpc_label * string :=
  sdpc_labelled_text (sdpa_spairs p) (sdpa_slen p) (sdpa_sdim p) (sdpa_sscale p) (sdpa_scausal p) false
    (orb round_qk use_mma) use_mma false false.

Definition sdpa_gpt_labelled_text (pairs dim scale : Z) (round_qk use_mma : bool) : sdpc_label * string :=
  sdpc_labelled_text pairs 512%Z dim (Some scale) true true round_qk use_mma true false.

Definition sdpa_warp_labelled_text (pairs length dim : Z) (scale : option Z)
    (causal packed_k use_mma check_mask : bool) : sdpc_label * string :=
  sdpc_labelled_text pairs length dim scale causal packed_k use_mma use_mma check_mask true.

Theorem sdpa_emit_proved : forall pairs length dim scale causal packed_k round_qk use_mma check_mask prune out,
  sdpc_labelled_text pairs length dim scale causal packed_k round_qk use_mma check_mask prune =
    (SdpcAsyncSyncProved, out) ->
  let warp := orb use_mma prune in
  let prog := sdpa_prog pairs length dim scale causal packed_k round_qk use_mma check_mask prune in
  out = sdpc_print_module pairs length dim check_mask warp prog /\
  forall bo tc,
    bridge_safe (ring_st0g (sdpa_slots warp) sdpa_workers) (solo (bk_trace sdpa_workers bo tc prog)) /\
    thread_settled (bk_trace sdpa_workers bo tc prog).
Proof.
  exact sdpc_labelled_text_proved.
Qed.

Theorem sdpa_bind_emit_proved : forall target stages qa va normals wide round_qk use_mma pairs len dim plan out,
  sdpa_bind target stages qa va normals wide use_mma pairs len dim = Some plan ->
  sdpa_labelled_emission round_qk use_mma plan = (SdpcAsyncSyncProved, out) ->
  let prog := sdpa_prog (sdpa_pairs plan) (sdpa_length plan) (sdpa_dim plan) None false true
                (orb round_qk use_mma) use_mma false false in
  out = sdpc_print_module (sdpa_pairs plan) (sdpa_length plan) (sdpa_dim plan) false (orb use_mma false) prog /\
  forall bo tc,
    bridge_safe (ring_st0g (sdpa_slots (orb use_mma false)) sdpa_workers) (solo (bk_trace sdpa_workers bo tc prog)) /\
    thread_settled (bk_trace sdpa_workers bo tc prog).
Proof.
  intros target stages qa va normals wide round_qk use_mma pairs len dim plan out _ H.
  exact (sdpc_labelled_text_proved _ _ _ _ _ _ _ _ _ _ out H).
Qed.

Theorem sdpa_scalar_bind_emit_proved : forall target st powers normals wide round_qk use_mma pairs len dim scale causal plan out,
  sdpa_scalar_bind target st powers normals wide use_mma pairs len dim scale causal = Some plan ->
  sdpa_scalar_labelled_emission round_qk use_mma plan = (SdpcAsyncSyncProved, out) ->
  let prog := sdpa_prog (sdpa_spairs plan) (sdpa_slen plan) (sdpa_sdim plan) (sdpa_sscale plan)
                (sdpa_scausal plan) false (orb round_qk use_mma) use_mma false false in
  out = sdpc_print_module (sdpa_spairs plan) (sdpa_slen plan) (sdpa_sdim plan) false (orb use_mma false) prog /\
  forall bo tc,
    bridge_safe (ring_st0g (sdpa_slots (orb use_mma false)) sdpa_workers) (solo (bk_trace sdpa_workers bo tc prog)) /\
    thread_settled (bk_trace sdpa_workers bo tc prog).
Proof.
  intros target st powers normals wide round_qk use_mma pairs len dim scale causal plan out _ H.
  exact (sdpc_labelled_text_proved _ _ _ _ _ _ _ _ _ _ out H).
Qed.
