# ParallelKernelBench Full Sweep Report (KCert Phase 7 Certified Multi-GPU Compiler)

## Testbed & Configuration

- **GPUs:** `2x NVIDIA A100 80GB PCIe, NVIDIA A100 80GB PCIe` (`sm_80`)
- **PyTorch / CUDA:** `torch 2.11.0+cu128` / `CUDA 12.8`
- **Evaluator:** Unmodified `togethercomputer/ParallelKernelBench` `run_local.py --mode eval --solution cuda`
- **Parameters:** `nproc=2`, `dtype=bfloat16`, `shape=(1024, 1024)`, `trials=1`, `atol=0.01`, `rtol=0.01`, `measure_perf=True`
- **Sync Validation Scope:** `PTX-only` (`KCERT_PKB_DISASSEMBLE=0`)

## Executive Summary

| Metric | Count |
|---|---:|
| Total ParallelKernelBench problems evaluated | **87** |
| Reference runnable on this GPU (`ref_rc == 0`) | **85** |
| Reference failed on this GPU (e.g., Hopper-only FP8/Triton on `sm_80`) | 2 |
| **Official PKB Eval Passed (`all_ok == True`)** | **84 / 85** (98.8%) |
| Passed — 100% KCert Certified Fused (0 NCCL fallbacks) | 2 |
| Passed — 100% KCert Certified Collectives (0 NCCL fallbacks) | 79 |
| Passed — KCert Certified + Honest NCCL Fallback (mixed) | 2 |
| Passed — Honest Host-Object / Unsupported NCCL Fallback only | 0 |
| Passed — Local / No-op only (0 collective calls executed) | 1 |
| KCert Failed (mismatch / runtime error) | 0 |
| KCert Timed Out | 1 |
| Total Certified KCert Collective Invocations (trial 0 rank 0) | 212 |
| Total NCCL Fallback Invocations (trial 0 rank 0) | 6 |
| Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified (PTX-only) | 64 / 64 |
| Total Compiled Kernel Instances Sync-Verified (PTX-only) | 144 / 144 |

## Honest Fallback Reasons (Complete Accounting)

| Fallback Reason | Call Count |
|---|---:|
| `all_gather_object:host_python_object` | 5 |
| `all_reduce:unsupported_dtype:torch.float64` | 1 |

## Performance Summary (`--measure-perf`)

- **Measured Problems:** 84
- **Geometric Mean Speedup (KCert vs. PyTorch+NCCL):** `1.063x`
- **Median Speedup:** `1.076x`
- **Max Speedup:** `2.004x` (`43_fused_adam_grad_unshard_allgather`)

## Per-Problem Results

| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified | Ref ms | KCert ms | Speedup | Notes |
|---:|---|---|---|---:|---:|---|---:|---:|---:|---|
| 1 | `1_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.093 | 0.089 | 1.05x |  |
| 2 | `2_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.082 | 0.079 | 1.03x |  |
| 3 | `3_broadcast` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.088 | 0.078 | 1.12x |  |
| 4 | `4_reduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.093 | 0.081 | 1.15x |  |
| 5 | `5_scatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.136 | 0.128 | 1.07x |  |
| 6 | `6_gather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.133 | 0.170 | 0.79x |  |
| 7 | `7_reducescatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.085 | 0.078 | 1.08x |  |
| 8 | `8_alltoall` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.077 | 0.078 | 0.99x |  |
| 9 | `9_layernorm_backward` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.179 | 0.159 | 1.13x |  |
| 10 | `10_embedding_lookup` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.794 | 0.741 | 1.07x |  |
| 11 | `11_allgather_gemm_AT` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.164 | 0.152 | 1.08x |  |
| 12 | `12_allgather_gemm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.197 | 0.151 | 1.31x |  |
| 13 | `13_gemm_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.146 | 0.125 | 1.17x |  |
| 14 | `14_gemm_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.290 | 0.220 | 1.32x |  |
| 15 | `15_combined_sharded_gemms` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.353 | 0.335 | 1.05x |  |
| 16 | `16_gemm_reducescatter` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.127 | 0.121 | 1.05x |  |
| 17 | `17_rope_allgather` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.419 | 0.436 | 0.96x |  |
| 18 | `18_tp_rms_norm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.215 | 0.195 | 1.10x |  |
| 19 | `19_blocked_fp8_quantize` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 0/2] Backend=cuda GPU 0[Rank 1/2] Backend=cuda GPU 1 |
| 20 | `20_blocked_fp8_dequantize` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.143 | 0.139 | 1.03x |  |
| 21 | `21_clip_grad_norm_no_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.380 | 0.349 | 1.09x |  |
| 22 | `22_clip_grad_norm_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.478 | 0.453 | 1.05x |  |
| 23 | `23_grad_acc_loss` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.157 | 0.146 | 1.08x |  |
| 24 | `24_load_balancing_loss_fn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.275 | 0.251 | 1.09x |  |
| 25 | `25_importance_sampling_loss` | `path_a_collective` | `passed_kcert_certified` | 7 | 0 | 4/4 | 1.673 | 1.353 | 1.24x |  |
| 26 | `26_moe_token_preprocess` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.380 | 0.279 | 1.36x |  |
| 27 | `27_moe_all2all_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.084 | 0.096 | 0.88x |  |
| 28 | `28_moe_pre_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.454 | 0.386 | 1.18x |  |
| 29 | `29_moe_post_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.495 | 0.449 | 1.10x |  |
| 30 | `30_moe_epgroupgemm_lora_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.137 | 0.138 | 0.99x |  |
| 31 | `31_fused_moe_fwd` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.612 | 1.415 | 1.14x |  |
| 32 | `32_fused_moe_fwd_lora` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.661 | 1.558 | 1.07x |  |
| 33 | `33_ulysses_all_to_all_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.124 | 0.138 | 0.90x |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.075 | 0.072 | 1.04x |  |
| 35 | `35_ulysses_all_gather_variable_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.374 | 0.383 | 0.97x |  |
| 36 | `36_ulysses_gather_seq_scatter_heads` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.234 | 0.167 | 1.40x |  |
| 37 | `37_ulysses_gather_heads_scatter_seq` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.162 | 0.219 | 0.74x |  |
| 38 | `38_ulysses_gather_seq_scatter_heads_qkv` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.209 | 0.208 | 1.00x |  |
| 39 | `39_ulysses_attention_e2e` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.842 | 0.781 | 1.08x |  |
| 40 | `40_ddp` | `path_a_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | 1.957 | 1.747 | 1.12x |  |
| 41 | `41_zero1_optimizer_shard` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.840 | 1.667 | 1.10x |  |
| 42 | `42_zero2_optimizer_shard_grad` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.838 | 1.696 | 1.08x |  |
| 43 | `43_fused_adam_grad_unshard_allgather` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.310 | 0.155 | 2.00x |  |
| 44 | `44_quantized_grad_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.347 | 0.321 | 1.08x |  |
| 45 | `45_reducescatter_fused_rmsnorm` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.238 | 0.203 | 1.17x |  |
| 46 | `46_gemv_decode` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.285 | 0.219 | 1.30x |  |
| 47 | `47_fsdp_step_e2e` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 1.816 | 1.721 | 1.05x |  |
| 48 | `48_fsdp_and_tp` | `path_b_dynamic_collective` | `kcert_timeout` | 3 | 0 | 1/1 | - | - | - | Interrupted; stopping torchrun... |
| 49 | `49_moe_ep_balanced` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.421 | 1.428 | 0.99x |  |
| 50 | `50_moe_ep_wide` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.628 | 1.453 | 1.12x |  |
| 51 | `51_moe_ep_narrow` | `path_b_dynamic_collective` | `passed_kcert_noop_only` | 0 | 0 | - | 1.132 | 1.026 | 1.10x |  |
| 52 | `52_fp8_reduce_scatter_grads` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.355 | 0.309 | 1.15x |  |
| 53 | `53_fp8_allgather_params` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.332 | 0.302 | 1.10x |  |
| 54 | `54_ring_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.957 | 0.975 | 0.98x |  |
| 55 | `55_ring_attention_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.646 | 0.578 | 1.12x |  |
| 56 | `56_ring_attention_pp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.762 | 0.718 | 1.06x |  |
| 57 | `57_ring_attention_backward_dp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.794 | 0.728 | 1.09x |  |
| 58 | `58_openclip_contrastive_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.511 | 0.510 | 1.00x |  |
| 59 | `59_physicsnemo_distributed_rfft` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 1 | 0 | 1/1 | - | - | - | Wrote per-rank perf to: /tmp/pkb-inspect/logs/pkb_worker/pkb_59_physicsnemo_distributed_rfft_cuda_t0_ad40a51c |
| 60 | `60_physicsnemo_distributed_irfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 3.138 | 4.802 | 0.65x |  |
| 61 | `61_gsplat_3d_gaussian_splatting` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 4.604 | 4.286 | 1.07x |  |
| 62 | `62_torchharmonics_spherical_convolution` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 55.316 | 55.973 | 0.99x |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 1 | 3 | 1/1 | 2.473 | 2.484 | 1.00x | fallbacks: all_gather_object:host_python_object=2, all_reduce:unsupported_dtype:torch.float64=1 |
| 64 | `64_gnn_neighbor_sampling` | `path_b_dynamic_collective` | `passed_kcert_certified` | 14 | 0 | 4/4 | 71.941 | 69.968 | 1.03x |  |
| 65 | `65_gnn_feature_exchange_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.152 | 0.176 | 0.86x |  |
| 66 | `66_gnn_feature_exchange_all2all_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.558 | 0.500 | 1.11x |  |
| 67 | `67_gnn_sparse_embedding_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | 0.537 | 0.571 | 0.94x |  |
| 68 | `68_gnn_sparse_feature_fetch_projection` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.839 | 0.731 | 1.15x |  |
| 69 | `69_gnn_negative_scoring` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 4/4 | 1.005 | 0.952 | 1.05x |  |
| 70 | `70_torchrec_kjt_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.942 | 1.096 | 0.86x |  |
| 71 | `71_hyena_conv1d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.366 | 0.368 | 0.99x |  |
| 72 | `72_hyena_forward_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 1/1 | 1.274 | 1.156 | 1.10x |  |
| 73 | `73_vocab_parallel_cross_entropy_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.562 | 0.433 | 1.30x |  |
| 74 | `74_fla_kimi_delta_attention_cp_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 16.862 | 15.637 | 1.08x |  |
| 75 | `75_fla_gated_deltanet_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 16.914 | 16.017 | 1.06x |  |
| 76 | `76_opensora_conv3d_allreduce` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 3.163 | 3.430 | 0.92x |  |
| 77 | `77_magi1_cso_async_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 7 | 0 | 2/2 | 28.077 | 29.440 | 0.95x |  |
| 78 | `78_magi1_tile_parallel_vae_decode` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 2 | 3 | 1/1 | 84.563 | 80.514 | 1.05x | fallbacks: all_gather_object:host_python_object=3 |
| 79 | `79_dinov2_distributed_knn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 8/8 | 1.082 | 0.830 | 1.30x |  |
| 80 | `80_dinov2_distributed_sinkhorn_knopp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 2.133 | 2.159 | 0.99x |  |
| 81 | `81_sam3_allgather_iou_suppression` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 0.691 | 0.954 | 0.72x |  |
| 82 | `82_vocab_parallel_log_prob_topk` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.681 | 0.615 | 1.11x |  |
| 83 | `83_vocab_parallel_log_prob_topk_chunked` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 2/2 | 2.267 | 2.056 | 1.10x |  |
| 84 | `84_vocab_parallel_log_prob_topk_chunked_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 1/1 | 2.749 | 2.532 | 1.09x |  |
| 85 | `85_distributed_sample_sort` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 6/6 | 2.149 | 2.102 | 1.02x |  |
| 86 | `86_tp_muon_orthogonalization` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | 1.006 | 0.854 | 1.18x |  |
| 87 | `87_conv2d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 2.735 | 2.709 | 1.01x |  |
