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
| Reference runnable on this GPU (`ref_rc == 0`) | **86** |
| Reference failed on this GPU (e.g., Hopper-only FP8/Triton on `sm_80`) | 1 |
| **Official PKB Eval Passed (`all_ok == True`)** | **85 / 86** (98.8%) |
| Passed — 100% KCert Certified Fused (0 NCCL fallbacks) | 0 |
| Passed — 100% KCert Certified Collectives (0 NCCL fallbacks) | 82 |
| Passed — KCert Certified + Honest NCCL Fallback (mixed) | 2 |
| Passed — Honest Host-Object / Unsupported NCCL Fallback only | 0 |
| Passed — Local / No-op only (0 collective calls executed) | 1 |
| KCert Failed (mismatch / runtime error) | 0 |
| KCert Timed Out | 1 |
| Total Certified KCert Collective Invocations (trial 0 rank 0) | 220 |
| Total NCCL Fallback Invocations (trial 0 rank 0) | 4 |
| Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified (PTX-only) | 56 / 56 |
| Total Compiled Kernel Instances Sync-Verified (PTX-only) | 160 / 160 |

## Honest Fallback Reasons (Complete Accounting)

| Fallback Reason | Call Count |
|---|---:|
| `all_gather_object:host_python_object` | 3 |
| `all_reduce:unsupported_dtype:torch.float64` | 1 |

## Performance Summary (`--measure-perf`)

- **Measured Problems:** 85
- **Geometric Mean Speedup (KCert vs. PyTorch+NCCL):** `0.761x`
- **Median Speedup:** `0.835x`
- **Max Speedup:** `1.241x` (`22_clip_grad_norm_ep`)

## Per-Problem Results

| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified | Ref ms | KCert ms | Speedup | Notes |
|---:|---|---|---|---:|---:|---|---:|---:|---:|---|
| 1 | `1_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.094 | 0.135 | 0.69x |  |
| 2 | `2_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.083 | 0.124 | 0.67x |  |
| 3 | `3_broadcast` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.093 | 0.126 | 0.73x |  |
| 4 | `4_reduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.091 | 0.127 | 0.71x |  |
| 5 | `5_scatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.188 | 0.201 | 0.94x |  |
| 6 | `6_gather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.138 | 0.216 | 0.64x |  |
| 7 | `7_reducescatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.088 | 0.130 | 0.67x |  |
| 8 | `8_alltoall` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.080 | 0.122 | 0.66x |  |
| 9 | `9_layernorm_backward` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.215 | 0.253 | 0.85x |  |
| 10 | `10_embedding_lookup` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.821 | 1.222 | 0.67x |  |
| 11 | `11_allgather_gemm_AT` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.240 | 0.196 | 1.23x |  |
| 12 | `12_allgather_gemm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.234 | 0.235 | 0.99x |  |
| 13 | `13_gemm_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.140 | 0.183 | 0.77x |  |
| 14 | `14_gemm_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.215 | 0.261 | 0.82x |  |
| 15 | `15_combined_sharded_gemms` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.353 | 0.397 | 0.89x |  |
| 16 | `16_gemm_reducescatter` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.122 | 0.169 | 0.72x |  |
| 17 | `17_rope_allgather` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.486 | 0.502 | 0.97x |  |
| 18 | `18_tp_rms_norm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.272 | 0.283 | 0.96x |  |
| 19 | `19_blocked_fp8_quantize` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 0/2] Backend=cuda GPU 0 |
| 20 | `20_blocked_fp8_dequantize` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.197 | 0.181 | 1.09x |  |
| 21 | `21_clip_grad_norm_no_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.414 | 0.398 | 1.04x |  |
| 22 | `22_clip_grad_norm_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.653 | 0.527 | 1.24x |  |
| 23 | `23_grad_acc_loss` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.155 | 0.185 | 0.83x |  |
| 24 | `24_load_balancing_loss_fn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.275 | 0.298 | 0.92x |  |
| 25 | `25_importance_sampling_loss` | `path_a_collective` | `passed_kcert_certified` | 7 | 0 | 4/4 | 1.501 | 1.511 | 0.99x |  |
| 26 | `26_moe_token_preprocess` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.370 | 0.303 | 1.22x |  |
| 27 | `27_moe_all2all_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.080 | 0.360 | 0.22x |  |
| 28 | `28_moe_pre_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.382 | 0.627 | 0.61x |  |
| 29 | `29_moe_post_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.454 | 0.685 | 0.66x |  |
| 30 | `30_moe_epgroupgemm_lora_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.137 | 0.271 | 0.51x |  |
| 31 | `31_fused_moe_fwd` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.516 | 1.965 | 0.77x |  |
| 32 | `32_fused_moe_fwd_lora` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.632 | 2.109 | 0.77x |  |
| 33 | `33_ulysses_all_to_all_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.125 | 0.476 | 0.26x |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.086 | 0.121 | 0.72x |  |
| 35 | `35_ulysses_all_gather_variable_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.377 | 1.006 | 0.38x |  |
| 36 | `36_ulysses_gather_seq_scatter_heads` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.191 | 0.558 | 0.34x |  |
| 37 | `37_ulysses_gather_heads_scatter_seq` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.229 | 0.513 | 0.45x |  |
| 38 | `38_ulysses_gather_seq_scatter_heads_qkv` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.210 | 0.570 | 0.37x |  |
| 39 | `39_ulysses_attention_e2e` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.836 | 1.828 | 0.46x |  |
| 40 | `40_ddp` | `path_a_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | 1.784 | 1.752 | 1.02x |  |
| 41 | `41_zero1_optimizer_shard` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.866 | 1.522 | 1.23x |  |
| 42 | `42_zero2_optimizer_shard_grad` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.848 | 1.517 | 1.22x |  |
| 43 | `43_fused_adam_grad_unshard_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.310 | 0.267 | 1.16x |  |
| 44 | `44_quantized_grad_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.334 | 0.367 | 0.91x |  |
| 45 | `45_reducescatter_fused_rmsnorm` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.242 | 0.275 | 0.88x |  |
| 46 | `46_gemv_decode` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.280 | 0.288 | 0.97x |  |
| 47 | `47_fsdp_step_e2e` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 1.775 | 1.711 | 1.04x |  |
| 48 | `48_fsdp_and_tp` | `path_b_dynamic_collective` | `kcert_timeout` | 3 | 0 | 1/1 | - | - | - | Interrupted; stopping torchrun... |
| 49 | `49_moe_ep_balanced` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.449 | 1.855 | 0.78x |  |
| 50 | `50_moe_ep_wide` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.598 | 1.879 | 0.85x |  |
| 51 | `51_moe_ep_narrow` | `path_b_dynamic_collective` | `passed_kcert_noop_only` | 0 | 0 | - | 1.116 | 1.026 | 1.09x |  |
| 52 | `52_fp8_reduce_scatter_grads` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.352 | 0.378 | 0.93x |  |
| 53 | `53_fp8_allgather_params` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.385 | 0.344 | 1.12x |  |
| 54 | `54_ring_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.932 | 1.242 | 0.75x |  |
| 55 | `55_ring_attention_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.610 | 0.593 | 1.03x |  |
| 56 | `56_ring_attention_pp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.683 | 0.970 | 0.70x |  |
| 57 | `57_ring_attention_backward_dp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.734 | 0.819 | 0.90x |  |
| 58 | `58_openclip_contrastive_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.500 | 0.785 | 0.64x |  |
| 59 | `59_physicsnemo_distributed_rfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 1.052 | 3.318 | 0.32x |  |
| 60 | `60_physicsnemo_distributed_irfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 4/4 | 3.145 | 6.913 | 0.46x |  |
| 61 | `61_gsplat_3d_gaussian_splatting` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 5/5 | 4.424 | 5.692 | 0.78x |  |
| 62 | `62_torchharmonics_spherical_convolution` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 55.700 | 57.724 | 0.96x |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 1 | 2 | 1/1 | 2.536 | 2.534 | 1.00x | fallbacks: all_gather_object:host_python_object=1, all_reduce:unsupported_dtype:torch.float64=1 |
| 64 | `64_gnn_neighbor_sampling` | `path_b_dynamic_collective` | `passed_kcert_certified` | 14 | 0 | 3/3 | 71.593 | 74.725 | 0.96x |  |
| 65 | `65_gnn_feature_exchange_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.153 | 0.513 | 0.30x |  |
| 66 | `66_gnn_feature_exchange_all2all_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 0.527 | 0.856 | 0.61x |  |
| 67 | `67_gnn_sparse_embedding_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.644 | 1.048 | 0.61x |  |
| 68 | `68_gnn_sparse_feature_fetch_projection` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | 0.813 | 2.171 | 0.38x |  |
| 69 | `69_gnn_negative_scoring` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 4/4 | 1.002 | 1.444 | 0.69x |  |
| 70 | `70_torchrec_kjt_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.929 | 1.412 | 0.66x |  |
| 71 | `71_hyena_conv1d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.363 | 0.637 | 0.57x |  |
| 72 | `72_hyena_forward_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 1/1 | 1.347 | 1.318 | 1.02x |  |
| 73 | `73_vocab_parallel_cross_entropy_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.540 | 0.580 | 0.93x |  |
| 74 | `74_fla_kimi_delta_attention_cp_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 17.201 | 17.004 | 1.01x |  |
| 75 | `75_fla_gated_deltanet_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 17.457 | 17.017 | 1.03x |  |
| 76 | `76_opensora_conv3d_allreduce` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 2/2 | 3.155 | 3.433 | 0.92x |  |
| 77 | `77_magi1_cso_async_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 7 | 0 | 2/2 | 28.084 | 39.887 | 0.70x |  |
| 78 | `78_magi1_tile_parallel_vae_decode` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 2 | 2 | 2/2 | 86.349 | 86.553 | 1.00x | fallbacks: all_gather_object:host_python_object=2 |
| 79 | `79_dinov2_distributed_knn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 8/8 | 1.114 | 1.088 | 1.02x |  |
| 80 | `80_dinov2_distributed_sinkhorn_knopp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 2.128 | 2.162 | 0.98x |  |
| 81 | `81_sam3_allgather_iou_suppression` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 0.673 | 1.455 | 0.46x |  |
| 82 | `82_vocab_parallel_log_prob_topk` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.691 | 0.679 | 1.02x |  |
| 83 | `83_vocab_parallel_log_prob_topk_chunked` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 2/2 | 2.278 | 2.989 | 0.76x |  |
| 84 | `84_vocab_parallel_log_prob_topk_chunked_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 1/1 | 2.704 | 2.734 | 0.99x |  |
| 85 | `85_distributed_sample_sort` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 4/4 | 2.060 | 2.563 | 0.80x |  |
| 86 | `86_tp_muon_orthogonalization` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | 1.145 | 1.096 | 1.04x |  |
| 87 | `87_conv2d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 2.742 | 2.706 | 1.01x |  |
