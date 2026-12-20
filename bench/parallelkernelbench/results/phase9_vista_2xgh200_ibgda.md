# KCert Phase 9 — Live 2-Node TACC Vista GH200 Validation Report

## Testbed & Slurm Provenance

| Field | Value |
|---|---|
| Hardware | 2 nodes × 1 `NVIDIA GH200 120GB` (`sm_90a`, compute capability `9.0`) |
| Interconnect | 400 Gb/s NDR InfiniBand (NVSHMEM IBGDA) (`NVSHMEM_IB_ENABLE_IBGDA=1`) |
| Software Stack | PyTorch `2.6.0+cu126`, CUDA 12.6 (`Build cuda_12.6.r12.6/compiler.34431801_0`), NVSHMEM 12.4, GCC 13.2.0 |
| Slurm Job | Job `1253096` on `c642-[002,011]` (single batched job, wall elapsed `84.8s`) |
| Multicast Probe | `cuDeviceGetAttribute(CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED=134, dev=0)` -> `rc=0`, `value=0` (`multicast_supported=False`, single GPU/node without intra-node NVSwitch) |

## Executive Summary

- **Suite A (Direct 2-Node 400 Gb/s IB IBGDA Primitives)**: **67/67 PASSED** (`203` certified IBGDA calls, **`0` NCCL fallbacks**).
  - Auto-selected `_IbgdaPool` (`transport="auto"`) with cross-arch precompiled `sm_90a` PTX capability discovery.
  - All 18 typed `all_reduce` (`f32`, `f64`, `bf16`, `f16`, `i32`, `i64` × `sum`, `max`, `min`) — `f64`, `i32`, `i64` verified **0-ULP bit-exact**.
  - All 18 typed `reduce_scatter_tensor` (**NEW Phase 9 IBGDA ReduceScatter**) across all 6 dtypes × 3 ops (`f64`, `i32`, `i64` **0-ULP bit-exact**) + 2 `reduce_scatter` list tests.
  - All 7 **NEW Phase 9 IBGDA P2P** (`dist.batch_isend_irecv` -> `kcert_ibgda_p2p_exchange_bytes`) tests: bidirectional ring (`1K`/`64K`/`256K` bf16), bidirectional Ring Attention KV pairs, and unidirectional `r0->r1` / `r1->r0` (**all bit-exact**).
  - Large-payload streaming (`10 MiB/rank` = `20 MiB` total and `20 MiB/rank` = `40 MiB` total `> 32 MiB` pool staging cap) across `all_gather_into_tensor`, `all_reduce`, and `reduce_scatter_tensor`.
  - `HostStreamBankReuse` verified (`same_stream_zero_bridges=0`, `multi_stream_bridges=20`, `100`-iter zero-host-sync anti-ABA ping-pong `max_err=0.0`).
- **Suite B (Hopper `sm_90a` Hardware `ptxas` + `cuobjdump`/`nvdisasm` `"PTX+SASS"` Binary Sync Verification)**: **50/50 PASSED (100% `"PTX+SASS"`)** on Vista CUDA 12.6.
  - **11/11** Hopper `sm_90a` single-node/NVLink kernels verified `"PTX+SASS"` with **both** `cuobjdump --dump-sass` and `nvdisasm --print-code` (including `LDGMC` multimem, `WGMMA`/`GMMA`, `UTMA`, `MBARRIER`, and `MEMBAR.ALL.SYS` / `LDG.E.STRONG.SYS` / `STG.E.STRONG.SYS`).
  - **39/39** NVSHMEM-linked IBGDA `sm_90a` cubins verified `"PTX+SASS"` via `ptxas -arch=sm_90a -c` -> `nvlink -arch=sm_90a` -> `cuobjdump --dump-sass`.
- **Suite C (2-Node GH200 ParallelKernelBench Sweep vs PyTorch NCCL over 400 Gb/s IB)**: **35/35 PASSED** (`33/35` with `nccl_fallbacks == 0`; `24/24` original PR #26 + `11/11` newly unlocked Phase 9 problems).
  - **Geomean speedup (all 35)**: **1.337×** (median **1.127×**).
  - **Geomean speedup (34 problems excluding `#48` `new_group` outlier)**: **1.188×** (median **1.120×**).
  - **Geomean speedup (original 24 PR #26 problems)**: **1.258×** (median **1.163×**; up from `1.251×`, and `#15` + `#47` dropped from `fb=1` to **`fb=0`** via IBGDA ReduceScatter).
  - **Geomean speedup (11 new Phase 9 problems)**: **1.527×** including `#48`, or **1.035×** (median **1.008×**) across the 10 non-`new_group` new problems.

> **Honesty Note on `#48_fsdp_and_tp`**: `#48` calls `dist.new_group()` inside `solution()` on every invocation. PyTorch NCCL pays fresh communicator bootstrap (`68.423 ms`), whereas KCert reuses its cached `_IbgdaPool` keyed by `(device_id, ranks_key)` (`0.917 ms`, `74.64×`). We therefore report both the all-35 geomean (`1.337×`) and the 34-problem geomean excluding `#48` (`1.188×`). `#48` used `warmup=3, measure=5` to avoid exhausting NCCL communicators.

## Suite B — Hopper `sm_90a` CUDA 12.6 `"PTX+SASS"` Verification Details

### 11 Hopper `sm_90a` Single-Node / NVLink Kernels (`cuobjdump` + `nvdisasm`)

| Kernel | Entry Point | `cuobjdump` Scope (CFG BBs) | `nvdisasm` Scope (CFG BBs) | SASS Insns | Hopper / `.SYS` Opcodes |
|---|---|---:|---:|---:|---|
| `graph_allgather_bytes` | `kcert_graph_allgather_bytes` | `PTX+SASS` (73) | `PTX+SASS` (73) | 584 | MBAR=4, SYS=6 |
| `graph_allreduce_f32_sum` | `kcert_graph_allreduce_f32_sum` | `PTX+SASS` (45) | `PTX+SASS` (45) | 464 | MBAR=4, SYS=6 |
| `graph_p2p_exchange_bytes` | `kcert_graph_p2p_exchange_bytes` | `PTX+SASS` (46) | `PTX+SASS` (46) | 368 | MBAR=4, SYS=6 |
| `hopper_tma_twoshot_allreduce_f32` | `kcert_hopper_tma_twoshot_allreduce_f32` | `PTX+SASS` (17) | `PTX+SASS` (17) | 200 | UTMA=2, MBAR=8, SYS=6 |
| `hopper_wgmma_gemm_reducescatter_bf16` | `kcert_hopper_wgmma_gemm_reducescatter_bf16` | `PTX+SASS` (22) | `PTX+SASS` (22) | 456 | GMMA=4, UTMA=2, MBAR=10, SYS=9 |
| `multimem_allreduce_bf16_sum` | `kcert_multimem_allreduce_bf16` | `PTX+SASS` (27) | `PTX+SASS` (27) | 208 | LDGMC=2, MBAR=8, SYS=6 |
| `multimem_allreduce_f16_sum` | `kcert_multimem_allreduce_f16` | `PTX+SASS` (27) | `PTX+SASS` (27) | 208 | LDGMC=2, MBAR=8, SYS=6 |
| `multimem_allreduce_f32_sum` | `kcert_multimem_allreduce_f32` | `PTX+SASS` (27) | `PTX+SASS` (27) | 208 | LDGMC=2, MBAR=8, SYS=6 |
| `tp_allgather_gemm_bf16_tc` | `kcert_tp_allgather_gemm_bf16_tc` | `PTX+SASS` (20) | `PTX+SASS` (20) | 472 | MBAR=4, SYS=6 |
| `tp_gemm_rs_bf16_tc` | `kcert_tp_gemm_reducescatter_bf16_tc` | `PTX+SASS` (12) | `PTX+SASS` (12) | 352 | MBAR=4, SYS=6 |
| `tp_gemm_rs_f16_tc` | `kcert_tp_gemm_reducescatter_f16_tc` | `PTX+SASS` (12) | `PTX+SASS` (12) | 352 | MBAR=4, SYS=6 |

### 39 NVSHMEM-Linked IBGDA `sm_90a` Kernels (`ptxas -c` + `nvlink` + `cuobjdump`)

All **39/39** linked IBGDA `sm_90a` cubins (`allgather_bytes`, `alltoall_bytes`, `p2p_exchange_bytes`, 18 `allreduce`, and 18 `reducescatter`) passed `assert_emitted_sync_valid(..., sass_text=sass)` with `sync_validation_scope == "PTX+SASS"` and `0` violations.

## Suite C — 2-Node GH200 InfiniBand ParallelKernelBench Results (35 Problems)

| ID | Problem | Phase 9 | Pass | KCert Calls | NCCL Fallbacks | NCCL-IB (ms) | KCert-IBGDA (ms) | Speedup | Notes |
|---:|---|:---:|:---:|---:|---:|---:|---:|---:|---|
| 1 | `1_allreduce` |  | PASS | 1 | 0 | 0.362 | 0.106 | 3.42× |  |
| 2 | `2_allgather` |  | PASS | 1 | 0 | 0.086 | 0.079 | 1.09× |  |
| 7 | `7_reducescatter` | NEW | PASS | 1 | 0 | 0.101 | 0.105 | 0.97× |  |
| 8 | `8_alltoall` |  | PASS | 1 | 0 | 0.103 | 0.081 | 1.26× |  |
| 9 | `9_layernorm_backward` |  | PASS | 2 | 0 | 0.185 | 0.149 | 1.24× |  |
| 11 | `11_allgather_gemm_AT` |  | PASS | 1 | 0 | 0.164 | 0.132 | 1.24× |  |
| 12 | `12_allgather_gemm` |  | PASS | 1 | 0 | 0.203 | 0.205 | 0.99× |  |
| 13 | `13_gemm_allreduce` |  | PASS | 1 | 0 | 0.366 | 0.113 | 3.23× |  |
| 14 | `14_gemm_allgather` |  | PASS | 1 | 0 | 0.241 | 0.211 | 1.14× |  |
| 15 | `15_combined_sharded_gemms` |  | PASS | 2 | 0 | 0.366 | 0.347 | 1.06× | `fb: 1 -> 0` via Phase 9 IBGDA RS |
| 16 | `16_gemm_reducescatter` | NEW | PASS | 1 | 0 | 0.130 | 0.099 | 1.31× |  |
| 17 | `17_rope_allgather` |  | PASS | 2 | 0 | 0.389 | 0.387 | 1.01× |  |
| 18 | `18_tp_rms_norm` |  | PASS | 1 | 0 | 0.204 | 0.160 | 1.28× |  |
| 19 | `19_blocked_fp8_quantize` |  | PASS | 2 | 0 | 0.350 | 0.314 | 1.11× |  |
| 20 | `20_blocked_fp8_dequantize` |  | PASS | 1 | 0 | 0.193 | 0.144 | 1.34× |  |
| 21 | `21_clip_grad_norm_no_ep` |  | PASS | 1 | 0 | 0.367 | 0.321 | 1.14× |  |
| 22 | `22_clip_grad_norm_ep` |  | PASS | 2 | 0 | 0.420 | 0.356 | 1.18× |  |
| 23 | `23_grad_acc_loss` |  | PASS | 1 | 0 | 0.154 | 0.099 | 1.56× |  |
| 24 | `24_load_balancing_loss_fn` |  | PASS | 1 | 0 | 0.270 | 0.239 | 1.13× |  |
| 34 | `34_ulysses_all_gather_into_tensor_primitive` |  | PASS | 1 | 0 | 0.086 | 0.079 | 1.09× |  |
| 40 | `40_ddp` |  | PASS | 1 | 3 | 1.336 | 1.401 | 0.95× | `broadcast:ibgda_unsupported_op:broadcast`×3 |
| 43 | `43_fused_adam_grad_unshard_allgather` |  | PASS | 1 | 0 | 0.216 | 0.182 | 1.19× |  |
| 44 | `44_quantized_grad_allreduce` |  | PASS | 1 | 0 | 0.306 | 0.253 | 1.21× |  |
| 45 | `45_reducescatter_fused_rmsnorm` | NEW | PASS | 1 | 0 | 0.202 | 0.191 | 1.06× |  |
| 46 | `46_gemv_decode` |  | PASS | 1 | 0 | 0.227 | 0.219 | 1.04× |  |
| 47 | `47_fsdp_step_e2e` |  | PASS | 2 | 0 | 0.899 | 0.878 | 1.02× | `fb: 1 -> 0` via Phase 9 IBGDA RS |
| 48 | `48_fsdp_and_tp` | NEW | PASS | 3 | 0 | 68.423 | 0.917 | 74.64× | `warmup=3, iter=5`; `new_group` cached by KCert |
| 52 | `52_fp8_reduce_scatter_grads` | NEW | PASS | 1 | 0 | 0.320 | 0.249 | 1.29× |  |
| 53 | `53_fp8_allgather_params` |  | PASS | 1 | 0 | 0.270 | 0.219 | 1.23× |  |
| 54 | `54_ring_attention` | NEW | PASS | 1 | 0 | 0.759 | 0.857 | 0.89× |  |
| 55 | `55_ring_attention_tp` | NEW | PASS | 1 | 0 | 0.538 | 0.530 | 1.01× |  |
| 56 | `56_ring_attention_pp` | NEW | PASS | 1 | 0 | 0.526 | 0.558 | 0.94× |  |
| 57 | `57_ring_attention_backward_dp` | NEW | PASS | 3 | 0 | 0.719 | 0.699 | 1.03× |  |
| 63 | `63_deepmd_kalman_filter_optimizer` | NEW | PASS | 2 | 1 | 2.154 | 2.149 | 1.00× | `all_gather_object:host_python_object`×1; `float64` AR+AG certified (`warmup=50, iter=50`) |
| 71 | `71_hyena_conv1d_boundary_exchange` | NEW | PASS | 1 | 0 | 0.261 | 0.280 | 0.93× |  |
