(** * KCert Multi-GPU Collectives: OCaml Extraction Export (Layer 8 — Kcert.Extract)

    Extracts the decidable multi-GPU protocol checker [mgpu_protocol_ok],
    the three certified MLIR 22 kernel emitters, and all eleven negative-control
    protocols into [outputs/multigpu/kcert_multigpu_core.ml].

    Uses [Kcert.Extract.Extraction] directly with ZERO new [Extract] directives
    (strict [ci/check_extraction.py] compliance). *)

From Stdlib Require Extraction.
From Kcert.Analyses.collective Require Import MultiGpuProtocolChecker.
From Kcert.Emit Require Import MultiGpuKernelEmitter MultiGpuFusedKernels.
From Kcert.Extract Require Import Extraction.

Set Extraction Output Directory ".".

Extraction "outputs/multigpu/kcert_multigpu_core.ml"
  mgpu_protocol_ok
  twoshot_allreduce_labelled_text
  tp_gemm_reducescatter_labelled_text
  tp_gemm_reducescatter_tf32_labelled_text
  tp_gemm_rs_tf32_bk32_labelled_text
  tp_allgather_gemm_tf32_labelled_text
  tp_gemm_allreduce_rmsnorm_tf32_labelled_text
  bk32_smem_bytes
  bk32_threads
  rmsnorm_bm
  rmsnorm_bn
  rmsnorm_smem_bytes
  ring_allgather_labelled_text
  bad_gpu_scope_proto
  bad_unsettled_proto
  bad_unfenced_async_proto
  bad_aba_epoch_proto
  bad_no_exit_bracket_proto
  bad_cyclic_deadlock_proto
  bad_cross_gpu_rw_race_proto
  bad_sync_after_async_proto
  bad_wrong_channel_settle_proto
  bad_push_peer_touch_race_proto
  bad_push_waw_race_proto.
