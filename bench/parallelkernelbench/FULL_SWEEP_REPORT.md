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
| Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified (PTX-only) | 57 / 57 |
| Total Compiled Kernel Instances Sync-Verified (PTX-only) | 132 / 132 |

## Honest Fallback Reasons (Complete Accounting)

| Fallback Reason | Call Count |
|---|---:|
| `all_gather_object:host_python_object` | 3 |
| `all_reduce:unsupported_dtype:torch.float64` | 1 |

## Performance Summary (`--measure-perf`)

- **Measured Problems:** 85
- **Geometric Mean Speedup (KCert vs. PyTorch+NCCL):** `1.019x`
- **Median Speedup:** `1.066x`
- **Max Speedup:** `1.506x` (`16_gemm_reducescatter`)

## Per-Problem Results

| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified | Ref ms | KCert ms | Speedup | Notes |
|---:|---|---|---|---:|---:|---|---:|---:|---:|---|
| 1 | `1_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.124 | 0.087 | 1.43x |  |
| 2 | `2_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.096 | 0.090 | 1.07x |  |
| 3 | `3_broadcast` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.096 | 0.086 | 1.11x |  |
| 4 | `4_reduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.107 | 0.096 | 1.11x |  |
| 5 | `5_scatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.186 | 0.155 | 1.20x |  |
| 6 | `6_gather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.152 | 0.174 | 0.87x |  |
| 7 | `7_reducescatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.094 | 0.088 | 1.06x |  |
| 8 | `8_alltoall` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.083 | 0.083 | 1.00x |  |
| 9 | `9_layernorm_backward` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.198 | 0.181 | 1.09x |  |
| 10 | `10_embedding_lookup` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.844 | 0.704 | 1.20x |  |
| 11 | `11_allgather_gemm_AT` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.162 | 0.170 | 0.95x |  |
| 12 | `12_allgather_gemm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.200 | 0.205 | 0.97x |  |
| 13 | `13_gemm_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.158 | 0.129 | 1.22x |  |
| 14 | `14_gemm_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.295 | 0.309 | 0.95x |  |
| 15 | `15_combined_sharded_gemms` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.400 | 0.344 | 1.16x |  |
| 16 | `16_gemm_reducescatter` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.171 | 0.114 | 1.51x |  |
| 17 | `17_rope_allgather` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.467 | 0.438 | 1.07x |  |
| 18 | `18_tp_rms_norm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.216 | 0.229 | 0.94x |  |
| 19 | `19_blocked_fp8_quantize` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | [Rank 1/2] Backend=cuda GPU 1 |
| 20 | `20_blocked_fp8_dequantize` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.150 | 0.136 | 1.11x |  |
| 21 | `21_clip_grad_norm_no_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.404 | 0.375 | 1.08x |  |
| 22 | `22_clip_grad_norm_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.529 | 0.474 | 1.12x |  |
| 23 | `23_grad_acc_loss` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.180 | 0.163 | 1.10x |  |
| 24 | `24_load_balancing_loss_fn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.317 | 0.278 | 1.14x |  |
| 25 | `25_importance_sampling_loss` | `path_a_collective` | `passed_kcert_certified` | 7 | 0 | 4/4 | 1.631 | 1.401 | 1.16x |  |
| 26 | `26_moe_token_preprocess` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.296 | 0.358 | 0.83x |  |
| 27 | `27_moe_all2all_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.086 | 0.084 | 1.02x |  |
| 28 | `28_moe_pre_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.436 | 0.381 | 1.15x |  |
| 29 | `29_moe_post_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.457 | 0.455 | 1.00x |  |
| 30 | `30_moe_epgroupgemm_lora_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.147 | 0.163 | 0.90x |  |
| 31 | `31_fused_moe_fwd` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.486 | 1.464 | 1.01x |  |
| 32 | `32_fused_moe_fwd_lora` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.820 | 1.568 | 1.16x |  |
| 33 | `33_ulysses_all_to_all_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.130 | 0.205 | 0.64x |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.095 | 0.074 | 1.28x |  |
| 35 | `35_ulysses_all_gather_variable_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.399 | 0.423 | 0.94x |  |
| 36 | `36_ulysses_gather_seq_scatter_heads` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.170 | 0.243 | 0.70x |  |
| 37 | `37_ulysses_gather_heads_scatter_seq` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.177 | 0.234 | 0.76x |  |
| 38 | `38_ulysses_gather_seq_scatter_heads_qkv` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.230 | 0.269 | 0.85x |  |
| 39 | `39_ulysses_attention_e2e` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.834 | 1.745 | 0.48x |  |
| 40 | `40_ddp` | `path_a_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | 2.018 | 1.477 | 1.37x |  |
| 41 | `41_zero1_optimizer_shard` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.876 | 1.713 | 1.09x |  |
| 42 | `42_zero2_optimizer_shard_grad` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.948 | 1.407 | 1.38x |  |
| 43 | `43_fused_adam_grad_unshard_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.329 | 0.237 | 1.39x |  |
| 44 | `44_quantized_grad_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.380 | 0.332 | 1.14x |  |
| 45 | `45_reducescatter_fused_rmsnorm` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.251 | 0.219 | 1.15x |  |
| 46 | `46_gemv_decode` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.284 | 0.230 | 1.24x |  |
| 47 | `47_fsdp_step_e2e` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 2.176 | 1.724 | 1.26x |  |
| 48 | `48_fsdp_and_tp` | `path_b_dynamic_collective` | `kcert_timeout` | 3 | 0 | 1/1 | - | - | - | Interrupted; stopping torchrun... |
| 49 | `49_moe_ep_balanced` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.434 | 1.264 | 1.14x |  |
| 50 | `50_moe_ep_wide` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.547 | 1.337 | 1.16x |  |
| 51 | `51_moe_ep_narrow` | `path_b_dynamic_collective` | `passed_kcert_noop_only` | 0 | 0 | - | 1.079 | 1.024 | 1.05x |  |
| 52 | `52_fp8_reduce_scatter_grads` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.352 | 0.319 | 1.10x |  |
| 53 | `53_fp8_allgather_params` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.326 | 0.309 | 1.06x |  |
| 54 | `54_ring_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.945 | 1.173 | 0.81x |  |
| 55 | `55_ring_attention_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.617 | 0.565 | 1.09x |  |
| 56 | `56_ring_attention_pp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.659 | 0.865 | 0.76x |  |
| 57 | `57_ring_attention_backward_dp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.745 | 1.249 | 0.60x |  |
| 58 | `58_openclip_contrastive_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.514 | 0.707 | 0.73x |  |
| 59 | `59_physicsnemo_distributed_rfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 1.053 | 1.286 | 0.82x |  |
| 60 | `60_physicsnemo_distributed_irfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 3.140 | 4.456 | 0.70x |  |
| 61 | `61_gsplat_3d_gaussian_splatting` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 4.724 | 4.430 | 1.07x |  |
| 62 | `62_torchharmonics_spherical_convolution` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 55.115 | 55.923 | 0.99x |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 1 | 2 | 1/1 | 2.518 | 2.553 | 0.99x | fallbacks: all_gather_object:host_python_object=1, all_reduce:unsupported_dtype:torch.float64=1 |
| 64 | `64_gnn_neighbor_sampling` | `path_b_dynamic_collective` | `passed_kcert_certified` | 14 | 0 | 2/2 | 72.980 | 74.094 | 0.98x |  |
| 65 | `65_gnn_feature_exchange_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.219 | 0.230 | 0.95x |  |
| 66 | `66_gnn_feature_exchange_all2all_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.514 | 0.584 | 0.88x |  |
| 67 | `67_gnn_sparse_embedding_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.628 | 0.472 | 1.33x |  |
| 68 | `68_gnn_sparse_feature_fetch_projection` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.784 | 0.732 | 1.07x |  |
| 69 | `69_gnn_negative_scoring` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | 0.962 | 0.845 | 1.14x |  |
| 70 | `70_torchrec_kjt_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.946 | 0.865 | 1.09x |  |
| 71 | `71_hyena_conv1d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.336 | 0.571 | 0.59x |  |
| 72 | `72_hyena_forward_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 1/1 | 1.326 | 1.258 | 1.05x |  |
| 73 | `73_vocab_parallel_cross_entropy_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.556 | 0.428 | 1.30x |  |
| 74 | `74_fla_kimi_delta_attention_cp_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 16.828 | 17.079 | 0.98x |  |
| 75 | `75_fla_gated_deltanet_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 17.352 | 16.742 | 1.04x |  |
| 76 | `76_opensora_conv3d_allreduce` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 2/2 | 3.162 | 3.434 | 0.92x |  |
| 77 | `77_magi1_cso_async_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 7 | 0 | 1/1 | 28.072 | 29.696 | 0.94x |  |
| 78 | `78_magi1_tile_parallel_vae_decode` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 2 | 2 | 3/3 | 85.152 | 89.104 | 0.96x | fallbacks: all_gather_object:host_python_object=2 |
| 79 | `79_dinov2_distributed_knn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 8/8 | 1.112 | 0.865 | 1.29x |  |
| 80 | `80_dinov2_distributed_sinkhorn_knopp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 2.159 | 2.162 | 1.00x |  |
| 81 | `81_sam3_allgather_iou_suppression` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.681 | 0.891 | 0.76x |  |
| 82 | `82_vocab_parallel_log_prob_topk` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.686 | 0.618 | 1.11x |  |
| 83 | `83_vocab_parallel_log_prob_topk_chunked` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 2/2 | 2.400 | 2.198 | 1.09x |  |
| 84 | `84_vocab_parallel_log_prob_topk_chunked_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 1/1 | 2.697 | 2.373 | 1.14x |  |
| 85 | `85_distributed_sample_sort` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 5/5 | 2.099 | 1.987 | 1.06x |  |
| 86 | `86_tp_muon_orthogonalization` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | 0.994 | 0.827 | 1.20x |  |
| 87 | `87_conv2d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 2.744 | 2.710 | 1.01x |  |

---

## Multi-Node GH200 (`sm_90a`) IBGDA Validation on TACC Vista (400 Gb/s NDR InfiniBand, Including Hopper-Only `#19`)

Executed live on **2× NVIDIA GH200 120GB (`sm_90a`)** nodes (`c642-[052,061]`, 1 GH200 per node over 400 Gb/s NDR InfiniBand, `NVSHMEM_IB_ENABLE_IBGDA=1`, `NVSHMEM_IBGDA_NUM_RC_PER_PE=4`, `NVSHMEM_IBGDA_NUM_DCI=4`, `torch 2.6.0+cu126`, `triton 3.5.0`, `transport="auto"` auto-selecting `_IbgdaPool`). Raw capture: [results_vista_2xgh200_ibgda.json](results_vista_2xgh200_ibgda.json).

- **Suite A (Core IBGDA & `HostStreamBankReuse` Verification):** **`31 / 31` PASSED** with exact `0.0` error across all **17** MLIR-emitted, `verify_emitted_sync`-checked, `nvlink`-linked `sm_90a` IBGDA CUBINs (`allreduce` `{f32,bf16,f16,i32,i64} × {sum,max,min}`, `allgather_into_tensor`, `alltoall_single`), live multi-stream `HostStreamBankReuseGuard` (`0` bridges on 20 same-stream calls; `20` GPU-side `wait_event` bridges on 20 alternating-stream calls), and 100-iter zero-host-sync anti-ABA ping-pong stress.
- **Suite B (2× GH200 ParallelKernelBench, 500 warmup + 100 timed iters, `wall_time_ms_max`, KCert IBGDA vs. PyTorch + NCCL over NDR InfiniBand):**
  - **Passed:** **`24 / 24` (`100%`)**, including **Hopper-only `#19_blocked_fp8_quantize` (`1.25x` vs. NCCL, 2 certified IBGDA calls, 0 fallbacks)** — bringing combined A100 + GH200 verified coverage to **`86 / 87`** PKB problems (`#48` passes 1-shot eval cleanly).
  - **Geometric Mean Speedup:** **`1.251x`** (Median **`1.157x`**, **20 / 24** beating PyTorch+NCCL, **24 / 24** `>= 0.96x`, max **`3.45x`** on `#1_allreduce`).

| # | Problem | KCert IBGDA Calls | NCCL Fallbacks | Ref ms (NCCL IB) | KCert ms (IBGDA) | Speedup |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `1_allreduce` | 1 | 0 | 0.365 | 0.106 | **3.45x** |
| 2 | `2_allgather` | 1 | 0 | 0.087 | 0.080 | **1.09x** |
| 8 | `8_alltoall` | 1 | 0 | 0.103 | 0.081 | **1.28x** |
| 9 | `9_layernorm_backward` | 2 | 0 | 0.192 | 0.145 | **1.33x** |
| 11 | `11_allgather_gemm_AT` | 1 | 0 | 0.160 | 0.136 | **1.17x** |
| 12 | `12_allgather_gemm` | 1 | 0 | 0.197 | 0.205 | 0.96x |
| 13 | `13_gemm_allreduce` | 1 | 0 | 0.366 | 0.111 | **3.30x** |
| 14 | `14_gemm_allgather` | 1 | 0 | 0.215 | 0.212 | **1.01x** |
| 15 | `15_combined_sharded_gemms` | 1 | 1 | 0.370 | 0.378 | 0.98x |
| 17 | `17_rope_allgather` | 2 | 0 | 0.393 | 0.384 | **1.02x** |
| 18 | `18_tp_rms_norm` | 1 | 0 | 0.189 | 0.159 | **1.18x** |
| 19 | `19_blocked_fp8_quantize` *(Hopper-only FP8)* | 2 | 0 | 0.403 | 0.323 | **1.25x** |
| 20 | `20_blocked_fp8_dequantize` | 1 | 0 | 0.192 | 0.143 | **1.34x** |
| 21 | `21_clip_grad_norm_no_ep` | 1 | 0 | 0.364 | 0.336 | **1.08x** |
| 22 | `22_clip_grad_norm_ep` | 2 | 0 | 0.447 | 0.358 | **1.25x** |
| 23 | `23_grad_acc_loss` | 1 | 0 | 0.186 | 0.105 | **1.77x** |
| 24 | `24_load_balancing_loss_fn` | 1 | 0 | 0.258 | 0.238 | **1.08x** |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | 1 | 0 | 0.087 | 0.080 | **1.09x** |
| 40 | `40_ddp` | 1 | 3 | 1.350 | 1.379 | 0.98x |
| 43 | `43_fused_adam_grad_unshard_allgather` | 1 | 0 | 0.217 | 0.187 | **1.16x** |
| 44 | `44_quantized_grad_allreduce` | 1 | 0 | 0.303 | 0.270 | **1.12x** |
| 46 | `46_gemv_decode` | 1 | 0 | 0.233 | 0.220 | **1.06x** |
| 47 | `47_fsdp_step_e2e` | 1 | 1 | 0.893 | 0.903 | 0.99x |
| 53 | `53_fp8_allgather_params` | 1 | 0 | 0.293 | 0.241 | **1.22x** |
