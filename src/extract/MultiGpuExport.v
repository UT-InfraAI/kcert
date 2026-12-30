(** * KCert Multi-GPU Collectives: OCaml Extraction Export (Layer 8 — Kcert.Extract)

    Extracts:
    - Decidable protocol checker [mgpu_protocol_ok] and structured IR validator
      [ckir_ok]
    - Sharded pipeline verifier [sharded_pipeline_ok] and verified fusion pass
      [fuse_sharded_stages] / [fuse_sharded_pipeline]
    - All 16 Phase 5/6 certified MLIR 22 emitters ([*_labelled]), each rendering
      MLIR via [render_mlir_stmts] and extracting [sync_manifest_json] directly
      from that exact same [list mlir_stmt] AST (zero companion shadow manifests)
    - All 25 Phase 7/8/9 [CollectiveIrPrinter] emitters (dtype-agnostic
      byte-copy collectives, typed reductions across f32/f64/bf16/f16/i32/i64 and
      sum/max/min, IBGDA, region-fused, async, multimem, and graph-epoch kernels)
      + [compile_ckir_program]
    - All 12 negative-control protocols

    Uses [Kcert.Extract.Extraction] directly with ZERO new [Extract] directives
    (strict [ci/check_extraction.py] compliance). *)

From Stdlib Require Extraction.
From Kcert.Spec.ir Require Import ShardedPipelineProgram.
From Kcert.Analyses.collective Require Import
  MultiGpuProtocolChecker
  CollectiveKernelIR
  ShardedFusionPass
  HostStreamBankReuse
  DeviceEpochGraphReuse
  MultimemCollectiveBridge
  GenericTileFusion
  DualStreamOverlap.
From Kcert.Emit Require Import
  MultiGpuKernelEmitter
  MultiGpuFusedKernels
  MultiGpuHopperKernels
  CollectiveIrPrinter.
From Kcert.Extract Require Import Extraction.

Set Extraction Output Directory ".".

Extraction "outputs/multigpu/kcert_multigpu_core.ml"
  mgpu_protocol_ok
  ckir_ok
  ckir_ibgda_p_m4_ok
  sharded_pipeline_ok
  gemm_allreduce_rmsnorm_sharded_pipeline
  fuse_sharded_stages
  fuse_sharded_pipeline
  fuse_generic_stages
  fuse_generic_pipeline
  splice_fused_region
  splice_fused_regions
  generic_fusion_plan_ok
  generic_fusion_ok
  can_fuse_producer_pipe
  can_fuse_consumer_pipe
  can_fuse_monoid_ring
  gf_example_dists
  gf_rmsnorm_coupled
  gf_rs_hidden
  gf_ag_kdim
  gf_gemm_kdim_hom
  gf_gemm_kdim_coupled
  gf_gemm_row_sum
  gf_ar_max
  gf_p2p_ring
  gf_deltanet_noncomm_scan
  dual_stream_plan_ok
  mk_dso_chunk_desc
  compile_ckir_program
  ckir_allgather_bytes_labelled
  ckir_alltoall_bytes_labelled
  ckir_alltoall_varlen_bytes_labelled
  ckir_broadcast_bytes_labelled
  ckir_scatter_bytes_labelled
  ckir_gather_bytes_labelled
  ckir_p2p_exchange_bytes_labelled
  ckir_allreduce_typed_labelled
  ckir_reducescatter_typed_labelled
  ckir_reduce_typed_labelled
  ckir_ibgda_allgather_bytes_labelled
  ckir_ibgda_allreduce_typed_labelled
  ckir_ibgda_alltoall_bytes_labelled
  ckir_ibgda_reducescatter_typed_labelled
  ckir_ibgda_p2p_exchange_bytes_labelled
  ckir_multimem_allreduce_labelled
  ckir_graph_allgather_bytes_labelled
  ckir_graph_p2p_exchange_bytes_labelled
  ckir_graph_allreduce_typed_labelled
  ckir_region_op_tag
  ckir_region_allgather_labelled
  ckir_region_alltoall_labelled
  ckir_region_allreduce_labelled
  ckir_async_p2p_exchange_bytes_labelled
  ckir_async_allgather_bytes_labelled
  ckir_async_alltoall_bytes_labelled
  ckir_neg_ibgda_missing_quiet
  ckir_neg_ibgda_generic_fence_not_quiet
  host_stream_plan_ok
  mk_host_launch_desc
  graph_epoch_plan_ok
  ckir_multimem_p_m3_ok
  mk_mm_collective_spec
  twoshot_allreduce_labelled
  tp_gemm_reducescatter_labelled
  tp_gemm_reducescatter_tf32_labelled
  tp_gemm_rs_tf32_bk32_labelled
  tp_gemm_rs_bf16_tc_labelled
  tp_gemm_rs_f16_tc_labelled
  tp_allgather_gemm_tf32_labelled
  tp_allgather_gemm_bf16_tc_labelled
  tp_gemm_allreduce_rmsnorm_tf32_labelled
  hopper_tma_twoshot_allreduce_f32_labelled
  hopper_wgmma_gemm_reducescatter_bf16_labelled
  twoshot_allreduce_bf16_labelled
  twoshot_allreduce_f16_labelled
  tree_allreduce_f32_labelled
  moe_alltoall_f32_labelled
  bk32_smem_bytes
  bk32_threads
  tc16_smem_bytes
  rmsnorm_bm
  rmsnorm_bn
  rmsnorm_smem_bytes
  ring_allgather_labelled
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
  bad_push_waw_race_proto
  bad_w3_mixed_push_pull_proto.
