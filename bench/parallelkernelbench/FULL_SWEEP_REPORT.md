# ParallelKernelBench Full Sweep Report (KCert Phase 7 Certified Multi-GPU Compiler)

## Testbed & Configuration

- **GPUs:** `2x NVIDIA A100 80GB PCIe, NVIDIA A100 80GB PCIe` (`sm_80`)
- **PyTorch / CUDA:** `torch 2.11.0+cu128` / `CUDA 12.8`
- **Evaluator:** Unmodified `togethercomputer/ParallelKernelBench` `run_local.py --mode eval --solution cuda`
- **Parameters:** `nproc=2`, `dtype=bfloat16`, `shape=(1024, 1024)`, `trials=1`, `atol=0.01`, `rtol=0.01`, `measure_perf=False`
- **Sync Validation Scope:** `PTX-only (disassemble=False)` (`KCERT_PKB_DISASSEMBLE=0`)

## Executive Summary

| Metric | Count |
|---|---:|
| Total ParallelKernelBench problems evaluated | **87** |
| Reference runnable on this GPU (`ref_rc == 0`) | **81** |
| Reference failed on this GPU (e.g., Hopper-only FP8/Triton on `sm_80`) | 6 |
| **Official PKB Eval Passed (`all_ok == True`)** | **81 / 81** (100.0%) |
| Passed — 100% KCert Certified Fused (0 NCCL fallbacks) | 0 |
| Passed — 100% KCert Certified Collectives (0 NCCL fallbacks) | 79 |
| Passed — KCert Certified + Honest NCCL Fallback (mixed) | 1 |
| Passed — Honest Host-Object / Unsupported NCCL Fallback only | 0 |
| Passed — Local / No-op only (0 collective calls executed) | 1 |
| KCert Failed (mismatch / runtime error) | 0 |
| KCert Timed Out | 0 |
| Total Certified KCert Collective Invocations (trial 0 rank 0) | 205 |
| Total NCCL Fallback Invocations (trial 0 rank 0) | 2 |
| Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified (PTX-only (disassemble=False)) | 54 / 54 |
| Total Compiled Kernel Instances Sync-Verified (PTX-only (disassemble=False)) | 148 / 148 |

## Honest Fallback Reasons (Complete Accounting)

| Fallback Reason | Call Count |
|---|---:|
| `all_gather_object:host_python_object` | 1 |
| `all_reduce:unsupported_dtype:torch.float64` | 1 |

## Per-Problem Results

| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified | Ref ms | KCert ms | Speedup | Notes |
|---:|---|---|---|---:|---:|---|---:|---:|---:|---|
| 1 | `1_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 2 | `2_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 3 | `3_broadcast` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 4 | `4_reduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 5 | `5_scatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 6 | `6_gather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 7 | `7_reducescatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 8 | `8_alltoall` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 9 | `9_layernorm_backward` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | - | - | - |  |
| 10 | `10_embedding_lookup` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | - | - | - |  |
| 11 | `11_allgather_gemm_AT` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 12 | `12_allgather_gemm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 13 | `13_gemm_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 14 | `14_gemm_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 15 | `15_combined_sharded_gemms` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | - | - | - |  |
| 16 | `16_gemm_reducescatter` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 17 | `17_rope_allgather` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | - | - | - |  |
| 18 | `18_tp_rms_norm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 19 | `19_blocked_fp8_quantize` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 0/2] Backend=cuda GPU 0[Rank 1/2] Backend=cuda GPU 1 |
| 20 | `20_blocked_fp8_dequantize` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 21 | `21_clip_grad_norm_no_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 22 | `22_clip_grad_norm_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | - | - | - |  |
| 23 | `23_grad_acc_loss` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 24 | `24_load_balancing_loss_fn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 25 | `25_importance_sampling_loss` | `path_a_collective` | `passed_kcert_certified` | 7 | 0 | 4/4 | - | - | - |  |
| 26 | `26_moe_token_preprocess` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 27 | `27_moe_all2all_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 28 | `28_moe_pre_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 29 | `29_moe_post_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 30 | `30_moe_epgroupgemm_lora_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | - | - | - |  |
| 31 | `31_fused_moe_fwd` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | - | - | - |  |
| 32 | `32_fused_moe_fwd_lora` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | - | - | - |  |
| 33 | `33_ulysses_all_to_all_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 35 | `35_ulysses_all_gather_variable_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | - | - | - |  |
| 36 | `36_ulysses_gather_seq_scatter_heads` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 37 | `37_ulysses_gather_heads_scatter_seq` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 38 | `38_ulysses_gather_seq_scatter_heads_qkv` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 39 | `39_ulysses_attention_e2e` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 40 | `40_ddp` | `path_a_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | - | - | - |  |
| 41 | `41_zero1_optimizer_shard` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 42 | `42_zero2_optimizer_shard_grad` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 43 | `43_fused_adam_grad_unshard_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 44 | `44_quantized_grad_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 45 | `45_reducescatter_fused_rmsnorm` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 46 | `46_gemv_decode` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 47 | `47_fsdp_step_e2e` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | - | - | - |  |
| 48 | `48_fsdp_and_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | - | - | - |  |
| 49 | `49_moe_ep_balanced` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 50 | `50_moe_ep_wide` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | - | - | - |  |
| 51 | `51_moe_ep_narrow` | `path_b_dynamic_collective` | `passed_kcert_noop_only` | 0 | 0 | - | - | - | - |  |
| 52 | `52_fp8_reduce_scatter_grads` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 53 | `53_fp8_allgather_params` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 54 | `54_ring_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 55 | `55_ring_attention_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 56 | `56_ring_attention_pp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 57 | `57_ring_attention_backward_dp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | - | - | - |  |
| 58 | `58_openclip_contrastive_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 59 | `59_physicsnemo_distributed_rfft` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | Interrupted; stopping torchrun... |
| 60 | `60_physicsnemo_distributed_irfft` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 1/2] Backend=cuda GPU 1[Rank 0/2] Backend=cuda GPU 0 |
| 61 | `61_gsplat_3d_gaussian_splatting` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 4/4 | - | - | - |  |
| 62 | `62_torchharmonics_spherical_convolution` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | - | - | - |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 1 | 2 | 1/1 | - | - | - | fallbacks: all_gather_object:host_python_object=1, all_reduce:unsupported_dtype:torch.float64=1 |
| 64 | `64_gnn_neighbor_sampling` | `path_b_dynamic_collective` | `passed_kcert_certified` | 14 | 0 | 2/2 | - | - | - |  |
| 65 | `65_gnn_feature_exchange_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 66 | `66_gnn_feature_exchange_all2all_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | - | - | - |  |
| 67 | `67_gnn_sparse_embedding_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 68 | `68_gnn_sparse_feature_fetch_projection` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 1/2] Backend=cuda GPU 1[Rank 0/2] Backend=cuda GPU 0 |
| 69 | `69_gnn_negative_scoring` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 4/4 | - | - | - |  |
| 70 | `70_torchrec_kjt_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | - | - | - |  |
| 71 | `71_hyena_conv1d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
| 72 | `72_hyena_forward_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 1/1 | - | - | - |  |
| 73 | `73_vocab_parallel_cross_entropy_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | - | - | - |  |
| 74 | `74_fla_kimi_delta_attention_cp_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | - | - | - |  |
| 75 | `75_fla_gated_deltanet_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | - | - | - |  |
| 76 | `76_opensora_conv3d_allreduce` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 2/2 | - | - | - |  |
| 77 | `77_magi1_cso_async_attention` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | Interrupted; stopping torchrun... |
| 78 | `78_magi1_tile_parallel_vae_decode` | `host_object_or_unsupported` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | Interrupted; stopping torchrun... |
| 79 | `79_dinov2_distributed_knn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 8/8 | - | - | - |  |
| 80 | `80_dinov2_distributed_sinkhorn_knopp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | - | - | - |  |
| 81 | `81_sam3_allgather_iou_suppression` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | - | - | - |  |
| 82 | `82_vocab_parallel_log_prob_topk` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | - | - | - |  |
| 83 | `83_vocab_parallel_log_prob_topk_chunked` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 2/2 | - | - | - |  |
| 84 | `84_vocab_parallel_log_prob_topk_chunked_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 1/1 | - | - | - |  |
| 85 | `85_distributed_sample_sort` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 4/4 | - | - | - |  |
| 86 | `86_tp_muon_orthogonalization` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | - | - | - |  |
| 87 | `87_conv2d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | - | - | - |  |
