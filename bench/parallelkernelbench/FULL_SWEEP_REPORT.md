# ParallelKernelBench Full Sweep Report (KCert Phase 9 Deep GPU Runtime & Certified Multi-GPU Compiler)

## Testbed & Configuration

- **Local 2× A100 (`sm_80`) Testbed:** `2× NVIDIA A100 80GB PCIe` (`sm_80`), `torch 2.11.0+cu128` / `CUDA 12.8`
- **Multi-Node GH200 (`sm_90a`) Testbed:** `2× NVIDIA GH200 120GB` across 2 TACC Vista nodes (`c642-[002,011]`, 400 Gb/s NDR InfiniBand, `NVSHMEM_IB_ENABLE_IBGDA=1`)
- **Evaluator:** Unmodified `togethercomputer/ParallelKernelBench` `run_local.py --mode eval --solution cuda`
- **Parameters:** `nproc=2`, `dtype=bfloat16`, `shape=(1024, 1024)`, `trials=1`, `atol=0.01`, `rtol=0.01`, `measure_perf=True`
- **Sync Validation Scope:** **`PTX+SASS`** (`KCERT_PKB_DISASSEMBLE=1 KCERT_VERIFY_SASS=1`, full `nvdisasm` disassembly + CFG translation validation on every compiled CUBIN)
- **Raw Ledgers:**
  - Phase 9 2× A100 (87 problems): [results/phase9_full_87_2xa100_deep_gpu.json](results/phase9_full_87_2xa100_deep_gpu.json) / [results/phase9_full_87_2xa100_deep_gpu.md](results/phase9_full_87_2xa100_deep_gpu.md)
  - Phase 9 2-Node TACC Vista GH200 (`sm_90a`, 400 Gb/s IB): [results/phase9_vista_2xgh200_ibgda.json](results/phase9_vista_2xgh200_ibgda.json) / [results/phase9_vista_2xgh200_ibgda.md](results/phase9_vista_2xgh200_ibgda.md)
  - Phase 8 2× A100 baseline: [results/phase8_full_87_2xa100_generic_fusion.json](results/phase8_full_87_2xa100_generic_fusion.json)

---

## Executive Summary & Phase 7 → Phase 8 → Phase 9 Progression (2× A100 `sm_80`)

| Metric | Phase 7 | Phase 8 | **Phase 9 (Final)** |
|---|---:|---:|---:|
| Total ParallelKernelBench problems evaluated | 87 | 87 | **87** |
| Reference runnable on `sm_80` (`ref_rc == 0`) | 86 | 85 *(transient `#59` ref crash)* | **86** *(only `#19` Hopper-only FP8)* |
| **Official PKB Eval Passed (`all_ok == True`) on `sm_80`** | 85 / 86 (98.8%) | 84 / 85 (98.8%) | **86 / 86 (100.0%)** |
| **Combined 2× A100 + 2-Node GH200 Verified PKB Coverage** | 86 / 87 | 86 / 87 | **87 / 87 (100.0%)** *(incl. `#19` on GH200 & `#48`)* |
| Passed — 100% KCert Certified Fused (`0` NCCL fallbacks) | 0 | 2 | **4** (`#17`, `#18`, `#43`, `#53`) |
| Passed — 100% KCert Certified Collectives (`0` NCCL fallbacks) | 82 | 79 | **79** |
| Passed — KCert Certified + Honest Host-Object Fallback (mixed) | 2 | 2 | **2** (`#63`, `#78`) |
| Passed — Local / No-op only (`0` collective calls executed) | 1 | 1 | **1** (`#51`) |
| KCert Failed (mismatch / runtime error) | 0 | 0 | **0** |
| KCert Timeout | 1 | 1 | **0** |
| Total Certified KCert Collective Invocations (trial 0 rank 0) | 220 | 212 | **212** |
| Total Certified KCert Fused Invocations (trial 0 rank 0) | 0 | 2 | **4** |
| **Numeric Dtype NCCL Fallbacks (`float64`, etc.)** | 1 (`f64`) | 1 (`f64`) | **0** |
| Host-Object NCCL Fallbacks (`all_gather_object:host_python_object`) | 3 | 5 | **5** (`#63`×2, `#78`×3) |
| **Sync Validation Scope** | `PTX-only` | `PTX-only` | **`PTX+SASS`** |
| **Distinct Compiled CUBINs (`cubin_sha256`) Sync-Verified** | 57 / 57 (PTX) | 64 / 64 (PTX) | **65 / 65 (`100% PTX+SASS`)** |
| **Total Compiled Kernel Instances Sync-Verified** | 132 / 132 (PTX) | 144 / 144 (PTX) | **145 / 145 (`100% PTX+SASS`, `sass_has_sys_ops=145/145`)** |
| **Overall Geomean Speedup (all measured problems)** | `1.019x` (85) | `1.063x` (84) | **`1.069x`** (85) |
| **Distributed-Subset Geomean Speedup (`kcert_calls > 0`)** | — | — | **`1.070x`** (84) |
| **Fused-Subset Geomean Speedup (`passed_kcert_fused`)** | — | — | **`1.658x`** (4) |
| **Median Speedup** | `1.066x` | `1.076x` | **`1.069x`** |
| **Max Speedup** | `1.506x` (`#16`) | `2.004x` (`#43`) | **`2.823x` (`17_rope_allgather`)** |

### Key Phase 9 Highlights & Verification Guarantees

1. **`86 / 86 (100.0%)` on 2× A100 (`sm_80`) and `87 / 87 (100.0%)` Combined Coverage with 2-Node GH200 (`sm_90a`):** Every runnable ParallelKernelBench problem on 2× A100 passes official `run_local.py --mode eval` with `0` failures and `0` timeouts. Only `#19_blocked_fp8_quantize` is Hopper-only (`reference_failed_on_gpu` on `sm_80`), and `#19` passes on 2-node Vista GH200 (`sm_90a`) at **`1.11x`**.
2. **Zero Numeric Dtype Fallbacks (`float64` Certified End-to-End):** Problem `#63_deepmd_kalman_filter_optimizer` compiles and executes `kcert_allreduce_typed(..., f64, sum)` natively with `PTX+SASS` verification (`0` numeric fallbacks across all 87 problems; `1.05x` speedup). The only 5 fallbacks in the entire sweep are host-side Python object serialization (`all_gather_object:host_python_object`: 2 calls in `#63`, 3 calls in `#78`).
3. **100% `"PTX+SASS"` Binary Sync Verification:** Every compiled kernel instance (`145 / 145` instances, `65 / 65` distinct `cubin_sha256` binaries) passed `verify_emitted_sync` across both emitted PTX and `nvdisasm`-disassembled SASS (`sync_verified == True` and `sass_has_sys_ops == True` on `145/145`, `0` violations).
4. **Hot-Path Runtime & Cost-Model Engineering (`0.985x → 1.069x` Geomean, `1.070x` Distributed-Subset Geomean, `1.658x` Fused Geomean):**
   - Eliminated unconditional `pool.rebind_group(pg)` walks (`if pool.group is not pg:`), added O(1) `dict.get` pool lookup, O(1) `_dtype_tag_map`, fast `_has_ibgda_pools` guard, zero-overhead `_ACTIVE_GRAPH_DEPTH == 0` eager CUDA-Graph check, zero-allocation `_cuda_getCurrentRawStream` fastlaunch dispatch, and zero-compute structural Path B passthrough + 1/2-tensor last-fallback shortcut.
   - **4 Certified Fused Kernels (`1.658x` geomean):** `#17_rope_allgather` (`2.82x`, Mode 1 0-ULP BF16 `fused_region_allgather:rope`), `#43_fused_adam_grad_unshard_allgather` (`2.01x`, Mode 1 `fused_region_allgather:adam`), `#18_tp_rms_norm` (`1.17x`, spliced convex FX subgraph + in-place `fused_region_allreduce:id+affine`), and `#53_fp8_allgather_params` (`1.15x`, Mode 1 `fused_region_allgather:fp8_dequant`).
   - **Cost-Model Gating on `sm_80`:** Automatic FX Mode 1 `tp_gemm_rs_{bf16,f16}_tc` routing on `sm_80` is gated to latency-bound shapes (`M*N*K <= 64M` MACs; Hopper `sm_90a` `wgmma` remains unconditional), keeping `#16_gemm_reducescatter` at **`1.15x`** via cuBLAS + certified `reducescatter_typed` while preserving direct `backend.gemm_reduce_scatter_bf16(...)` unconditionally.
5. **Honest `#48_fsdp_and_tp` Reference-Timeout Eval Fallback:** `48_fsdp_and_tp.py` creates `3× dist.new_group()` inside `solution()` on every call. Under `--measure-perf` (600 iters), unmodified PyTorch+NCCL `reference` itself leaks 1,800 NCCL communicators (`Too many open files` / 53+ GiB VRAM) and hangs before reaching KCert. `run_pkb_sweep.py` detects `reference` interruption cleanly and re-runs official `run_local.py --mode eval`, where `#48_fsdp_and_tp` **passes cleanly (`passed_kcert_certified`, `kcert=3, fb=0, 1/1 PTX+SASS`)** with `ref_ms/sol_ms/speedup` honestly omitted (`None`). On Vista GH200 (`warmup=3, iter=5`), `#48` passes end-to-end at **`74.64x`**.

## Honest Fallback Reasons (Complete Accounting — 2× A100)

| Fallback Reason | Call Count | Problems |
|---|---:|---|
| `all_gather_object:host_python_object` | 5 | `#63` (2), `#78` (3) |
| **Numeric dtype / tensor collective fallbacks** | **0** | *(none — `float64` now 100% certified)* |

## Phase 9 Fused Problems (`passed_kcert_fused`, 4 Problems, `1.658x` Geomean)

| # | Problem | Mode / Pattern | Kernel Op | Ref ms | KCert ms | Speedup | Phase 8 |
|---:|---|---|---|---:|---:|---:|---:|
| 17 | `17_rope_allgather` | `ModeInKernelRegion` / `rope_allgather` | `fused_region_allgather:rope` | 0.486 | 0.172 | **`2.82x`** | 0.96x (unfused) |
| 18 | `18_tp_rms_norm` | `ModeInKernelRegion` / `spliced_fx_subgraph` | `fused_region_allreduce:id+affine` | 0.266 | 0.228 | **`1.17x`** | 1.10x (unfused) |
| 43 | `43_fused_adam_grad_unshard_allgather` | `ModeInKernelRegion` / `adam_allgather` | `fused_region_allgather:adam` | 0.311 | 0.155 | **`2.01x`** | 2.00x |
| 53 | `53_fp8_allgather_params` | `ModeInKernelRegion` / `fp8_allgather_params` | `fused_region_allgather:fp8_dequant` | 0.332 | 0.290 | **`1.15x`** | 1.14x |

---

## Per-Problem Results (2× NVIDIA A100 80GB PCIe, `sm_80`, `PTX+SASS`)

| # | Problem | Intake Path | Outcome | KCert Calls | NCCL Fallbacks | Sync Verified (`PTX+SASS`) | Ref ms | KCert ms | Speedup | Notes |
|---:|---|---|---|---:|---:|---|---:|---:|---:|---|
| 1 | `1_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.095 | 0.093 | 1.03x |  |
| 2 | `2_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.080 | 0.088 | 0.91x |  |
| 3 | `3_broadcast` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.087 | 0.090 | 0.97x |  |
| 4 | `4_reduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.094 | 0.088 | 1.07x |  |
| 5 | `5_scatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.138 | 0.122 | 1.13x |  |
| 6 | `6_gather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.135 | 0.159 | 0.85x |  |
| 7 | `7_reducescatter` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.085 | 0.076 | 1.11x |  |
| 8 | `8_alltoall` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.078 | 0.087 | 0.89x |  |
| 9 | `9_layernorm_backward` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.182 | 0.160 | 1.14x |  |
| 10 | `10_embedding_lookup` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.769 | 0.693 | 1.11x |  |
| 11 | `11_allgather_gemm_AT` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.157 | 0.149 | 1.06x |  |
| 12 | `12_allgather_gemm` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.198 | 0.146 | **1.36x** |  |
| 13 | `13_gemm_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.139 | 0.127 | 1.10x |  |
| 14 | `14_gemm_allgather` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.279 | 0.180 | **1.55x** |  |
| 15 | `15_combined_sharded_gemms` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.360 | 0.305 | 1.18x |  |
| 16 | `16_gemm_reducescatter` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.125 | 0.108 | 1.15x |  |
| 17 | `17_rope_allgather` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.486 | 0.172 | **2.82x** | Mode 1 bit-exact BF16 `fused_rope_allgather` |
| 18 | `18_tp_rms_norm` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.266 | 0.228 | 1.17x | Spliced FX `fused_region_allreduce:id+affine` |
| 19 | `19_blocked_fp8_quantize` | `path_b_dynamic_collective` | `reference_failed_on_gpu` | 0 | 0 | - | - | - | - | Hopper-only FP8 on `sm_80` (PASSES on Vista GH200 at `1.11x`) |
| 20 | `20_blocked_fp8_dequantize` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.211 | 0.151 | **1.40x** |  |
| 21 | `21_clip_grad_norm_no_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.375 | 0.360 | 1.04x |  |
| 22 | `22_clip_grad_norm_ep` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 0.548 | 0.457 | 1.20x |  |
| 23 | `23_grad_acc_loss` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.152 | 0.154 | 0.99x |  |
| 24 | `24_load_balancing_loss_fn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.272 | 0.267 | 1.02x |  |
| 25 | `25_importance_sampling_loss` | `path_a_collective` | `passed_kcert_certified` | 7 | 0 | 4/4 | 1.501 | 1.334 | 1.12x |  |
| 26 | `26_moe_token_preprocess` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.297 | 0.285 | 1.04x |  |
| 27 | `27_moe_all2all_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.083 | 0.095 | 0.88x |  |
| 28 | `28_moe_pre_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.382 | 0.424 | 0.90x |  |
| 29 | `29_moe_post_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.434 | 0.476 | 0.91x |  |
| 30 | `30_moe_epgroupgemm_lora_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.138 | 0.123 | 1.12x |  |
| 31 | `31_fused_moe_fwd` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.620 | 1.405 | 1.15x |  |
| 32 | `32_fused_moe_fwd_lora` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.632 | 1.602 | 1.02x |  |
| 33 | `33_ulysses_all_to_all_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.121 | 0.135 | 0.90x |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.073 | 0.068 | 1.07x |  |
| 35 | `35_ulysses_all_gather_variable_primitive` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.374 | 0.313 | 1.19x |  |
| 36 | `36_ulysses_gather_seq_scatter_heads` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.162 | 0.158 | 1.02x |  |
| 37 | `37_ulysses_gather_heads_scatter_seq` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.159 | 0.168 | 0.95x |  |
| 38 | `38_ulysses_gather_seq_scatter_heads_qkv` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.209 | 0.211 | 0.99x |  |
| 39 | `39_ulysses_attention_e2e` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.814 | 0.799 | 1.02x |  |
| 40 | `40_ddp` | `path_a_collective` | `passed_kcert_certified` | 4 | 0 | 2/2 | 1.904 | 1.753 | 1.09x |  |
| 41 | `41_zero1_optimizer_shard` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.853 | 1.623 | 1.14x |  |
| 42 | `42_zero2_optimizer_shard_grad` | `path_a_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 1.836 | 1.808 | 1.02x |  |
| 43 | `43_fused_adam_grad_unshard_allgather` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.311 | 0.155 | **2.01x** | Mode 1 `fused_region_allgather:adam` |
| 44 | `44_quantized_grad_allreduce` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.336 | 0.311 | 1.08x |  |
| 45 | `45_reducescatter_fused_rmsnorm` | `path_a_fused` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.243 | 0.226 | 1.08x |  |
| 46 | `46_gemv_decode` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.281 | 0.190 | **1.48x** |  |
| 47 | `47_fsdp_step_e2e` | `path_a_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 1.803 | 1.747 | 1.03x |  |
| 48 | `48_fsdp_and_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | - | - | - | eval PASS; --measure-perf omitted: unmodified NCCL reference hangs leaking 3x new_group/iter across 600 perf iters |
| 49 | `49_moe_ep_balanced` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.608 | 1.394 | 1.15x |  |
| 50 | `50_moe_ep_wide` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 1.594 | 1.390 | 1.15x |  |
| 51 | `51_moe_ep_narrow` | `path_b_dynamic_collective` | `passed_kcert_noop_only` | 0 | 0 | - | 1.094 | 1.077 | 1.02x |  |
| 52 | `52_fp8_reduce_scatter_grads` | `path_a_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.350 | 0.312 | 1.12x |  |
| 53 | `53_fp8_allgather_params` | `path_a_collective` | `passed_kcert_fused` | 1 | 0 | 1/1 | 0.332 | 0.290 | 1.15x | Mode 1 `fused_region_allgather:fp8_dequant` |
| 54 | `54_ring_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.951 | 0.996 | 0.95x |  |
| 55 | `55_ring_attention_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.623 | 0.606 | 1.03x |  |
| 56 | `56_ring_attention_pp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.732 | 0.695 | 1.05x |  |
| 57 | `57_ring_attention_backward_dp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 1/1 | 0.736 | 0.736 | 1.00x |  |
| 58 | `58_openclip_contrastive_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.502 | 0.536 | 0.94x |  |
| 59 | `59_physicsnemo_distributed_rfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 1.051 | 1.563 | 0.67x |  |
| 60 | `60_physicsnemo_distributed_irfft` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 3.138 | 4.065 | 0.77x |  |
| 61 | `61_gsplat_3d_gaussian_splatting` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 4.543 | 4.112 | 1.10x |  |
| 62 | `62_torchharmonics_spherical_convolution` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 1/1 | 55.471 | 55.949 | 0.99x |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 2 | 2 | 2/2 | 2.527 | 2.404 | 1.05x | `f64` AR certified (`0` numeric fallbacks); `all_gather_object:host_python_object=2` |
| 64 | `64_gnn_neighbor_sampling` | `path_b_dynamic_collective` | `passed_kcert_certified` | 14 | 0 | 4/4 | 73.614 | 67.945 | 1.08x |  |
| 65 | `65_gnn_feature_exchange_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.155 | 0.236 | 0.66x |  |
| 66 | `66_gnn_feature_exchange_all2all_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.520 | 0.517 | 1.01x |  |
| 67 | `67_gnn_sparse_embedding_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 4/4 | 0.529 | 0.563 | 0.94x |  |
| 68 | `68_gnn_sparse_feature_fetch_projection` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.825 | 0.724 | 1.14x |  |
| 69 | `69_gnn_negative_scoring` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 4/4 | 0.906 | 0.890 | 1.02x |  |
| 70 | `70_torchrec_kjt_all2all` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 3/3 | 0.946 | 1.123 | 0.84x |  |
| 71 | `71_hyena_conv1d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 0.379 | 0.359 | 1.05x |  |
| 72 | `72_hyena_forward_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 4 | 0 | 1/1 | 1.300 | 1.148 | 1.13x |  |
| 73 | `73_vocab_parallel_cross_entropy_loss` | `path_b_dynamic_collective` | `passed_kcert_certified` | 3 | 0 | 2/2 | 0.543 | 0.432 | **1.26x** |  |
| 74 | `74_fla_kimi_delta_attention_cp_tp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 16.719 | 15.449 | 1.08x |  |
| 75 | `75_fla_gated_deltanet_cp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 3/3 | 17.463 | 15.699 | 1.11x |  |
| 76 | `76_opensora_conv3d_allreduce` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 2/2 | 3.166 | 3.442 | 0.92x |  |
| 77 | `77_magi1_cso_async_attention` | `path_b_dynamic_collective` | `passed_kcert_certified` | 7 | 0 | 2/2 | 28.079 | 29.397 | 0.95x |  |
| 78 | `78_magi1_tile_parallel_vae_decode` | `host_object_or_unsupported` | `passed_kcert_mixed_fallback` | 2 | 3 | 1/1 | 86.157 | 78.909 | 1.09x | fallbacks: all_gather_object:host_python_object=3 |
| 79 | `79_dinov2_distributed_knn` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 8/8 | 1.036 | 0.795 | **1.30x** |  |
| 80 | `80_dinov2_distributed_sinkhorn_knopp` | `path_b_dynamic_collective` | `passed_kcert_certified` | 5 | 0 | 2/2 | 2.169 | 2.163 | 1.00x |  |
| 81 | `81_sam3_allgather_iou_suppression` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 3/3 | 0.665 | 0.950 | 0.70x |  |
| 82 | `82_vocab_parallel_log_prob_topk` | `path_b_dynamic_collective` | `passed_kcert_certified` | 2 | 0 | 2/2 | 0.652 | 0.571 | 1.14x |  |
| 83 | `83_vocab_parallel_log_prob_topk_chunked` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 2/2 | 2.366 | 1.960 | **1.21x** |  |
| 84 | `84_vocab_parallel_log_prob_topk_chunked_backward` | `path_b_dynamic_collective` | `passed_kcert_certified` | 8 | 0 | 1/1 | 2.699 | 2.325 | 1.16x |  |
| 85 | `85_distributed_sample_sort` | `path_b_dynamic_collective` | `passed_kcert_certified` | 9 | 0 | 6/6 | 2.068 | 1.865 | 1.11x |  |
| 86 | `86_tp_muon_orthogonalization` | `path_b_dynamic_collective` | `passed_kcert_certified` | 6 | 0 | 2/2 | 0.994 | 0.795 | **1.25x** |  |
| 87 | `87_conv2d_boundary_exchange` | `path_b_dynamic_collective` | `passed_kcert_certified` | 1 | 0 | 1/1 | 2.743 | 2.706 | 1.01x |  |

---

## Multi-Node GH200 (`sm_90a`) Phase 9 IBGDA & Hopper `PTX+SASS` Validation on TACC Vista (400 Gb/s NDR InfiniBand)

Executed live on **2× NVIDIA GH200 120GB (`sm_90a`)** nodes (`c642-[002,011]`, Slurm Job `1253096`, 1 GH200 per node over 400 Gb/s NDR InfiniBand (NVSHMEM IBGDA), `NVSHMEM_IB_ENABLE_IBGDA=1`, `torch 2.6.0+cu126`, `transport="auto"` auto-selecting `_IbgdaPool`). Full report: [results/phase9_vista_2xgh200_ibgda.md](results/phase9_vista_2xgh200_ibgda.md) / [results/phase9_vista_2xgh200_ibgda.json](results/phase9_vista_2xgh200_ibgda.json).

- **Suite A (Direct 2-Node 400 Gb/s IB IBGDA Primitives):** **`67 / 67` PASSED** (`203` certified IBGDA calls, **`0` NCCL fallbacks**), covering all 18 typed `all_reduce` (`f32, f64, bf16, f16, i32, i64 × sum, max, min`), all 18 Phase 9 IBGDA `reduce_scatter_tensor` + 2 list `reduce_scatter`, 7 Phase 9 IBGDA P2P (`batch_isend_irecv` → `kcert_ibgda_p2p_exchange_bytes`) tests, `> 32 MiB` streaming collectives, and `HostStreamBankReuse` verification.
- **Suite B (Hopper `sm_90a` Hardware `ptxas` + `cuobjdump`/`nvdisasm` `"PTX+SASS"` Verification):** **`50 / 50` PASSED (`100% "PTX+SASS"`)** — `11/11` Hopper `sm_90a` NVLink/single-node kernels (`LDGMC` multimem, `WGMMA`/`GMMA`, `UTMA`, `MBARRIER`, `graph_*`, `tp_*_tc`) + `39/39` NVSHMEM-linked IBGDA `sm_90a` cubins with `0` violations.
- **Suite C (2-Node GH200 ParallelKernelBench Sweep vs. PyTorch+NCCL over 400 Gb/s IB):**
  - **Passed:** **`35 / 35` (`100.0%`)** (`33 / 35` with `0` NCCL fallbacks; `24 / 24` PR #26 problems + `11 / 11` newly unlocked Phase 9 problems including Hopper-only `#19_blocked_fp8_quantize` at `1.11x`, `#16_gemm_reducescatter` at `1.31x`, `#52_fp8_reduce_scatter_grads` at `1.29x`, `#48_fsdp_and_tp` at `74.64x`, `#54–#57` Ring Attention, `#63` `float64`, and `#71` Hyena).
  - **Geomean Speedup:** **`1.337x`** all 35 / **`1.188x`** across 34 problems excluding `#48` `new_group` outlier (median `1.120x`) / **`1.258x`** across the original 24 PR #26 problems.
  - **Combined Official ParallelKernelBench Coverage (2× A100 `86/86` + 2-Node GH200 `35/35` incl. `#19`):** **`87 / 87 (100.0%)`**!
