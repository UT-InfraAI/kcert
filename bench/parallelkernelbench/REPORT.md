# Certified Multi-GPU Compilation: ParallelKernelBench Tensor-Parallel Subset (2× A100 NV12, TF32 + P2P Push)

End-to-end certified multi-GPU compilation from KCert's extracted native OCaml verifier (`outputs/public/multigpu_core`) → MLIR 22.1.8 → `mlir-opt` → `validate_ptx` → `ptxas 12.3 (-arch=sm_80 -O3 --fmad=false)` → signed `build.json` cubin receipts → live execution over **2× NVIDIA A100 80GB PCIe (NV12)** vs. **PyTorch 2.11 (TF32 enabled) + NCCL**.

## Hardware & Toolchain
- **GPUs:** 2× NVIDIA A100 80GB PCIe (`sm_80`, NV12 12 bonded NVLinks, bidirectional P2P access & native atomics verified)
- **PyTorch / NCCL:** PyTorch `2.11.0+cu128` with **`allow_tf32 = True`** (cuBLAS TF32 Tensor Cores + NCCL)
- **Verified OCaml Core:** `outputs/public/multigpu_core` — **11/11 unsafe protocols statically rejected** in `<= 0.0029 ms`

## 1. PKB-TP-1: Certified 2-Sync P2P-Push Two-Shot AllReduce (`@kcert_twoshot_allreduce_f32`) vs. PyTorch + NCCL

Verified by `twoshot_push_protocol_ok` (`CRemoteWrite` direct push, 2 sync rounds, 4× ILP `vector<4xf32>`, single-CTA `SettleCta` fast path at 64 KB with `MEMBAR.GPU = 0`).

| Case | Payload | Launch | Emit+Check | KCert (μs) | PyTorch+NCCL (μs) | Speedup | KCert BusBW | Max Err vs FP64 | Bound Viol. | Bit-Eq Ranks |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ar_64KB` | 64 KB | `1×128` (SettleCta) | 1.52 ms | **44.0** | 56.0 | **1.27×** | 1.5 GB/s | `1.19e-07` | `0` | `True` |
| `ar_1MB` | 1024 KB | `108×256` (coop) | 1.66 ms | **26.8** | 53.3 | **1.99×** | 39.2 GB/s | `1.19e-07` | `0` | `True` |
| `ar_16MB` | 16384 KB | `108×256` (coop) | 1.42 ms | **130.5** | 163.8 | **1.25×** | 128.5 GB/s | `1.19e-07` | `0` | `True` |

## 2. PKB-TP-2: Certified A100 TF32 Tensor Core Fused `TP GEMM + ReduceScatter` (`@kcert_tp_gemm_reducescatter_tf32`) vs. PyTorch TF32 `matmul` + NCCL `reduce_scatter_tensor`

Uses A100 TF32 Tensor Cores (`nvvm.mma.sync m16n8k8` → `HMMA.1688.F32.TF32`), `nvvm.ldmatrix` (`LDSM.16.M88.4`), 3-stage `nvvm.cp.async.shared.global` (`LDGSTS`) padded SMEM pipeline, full-duplex interleaved tile ownership, NVLink P2P push (`CRemoteWrite`), and **zero whole-GPU grid barrier** (`MEMBAR.ALL.GPU = 0`, `stack_bytes = 0` on every cubin).

| Case | Shape `(M, N, K)` | Tile / Grid | Emit+Check | KCert TF32 Fused (μs) | PyTorch TF32+NCCL (μs) | (TF32 GEMM / NCCL RS) | Speedup | KCert TFLOPS/GPU | Err vs TF32 Ref (% Bound) | `HMMA` / `MEMBAR.GPU` |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `tp_gemm_rs_tf32_256x1024x1024` | `(256, 1024, 1024)` | `64×64×16` / `b=64` | 26.72 ms | **59.6** | 80.0 | (26.5 / 39.5 μs) | **1.34×** | 9.0 | `1.36e-05` (0.37%) | `48` / `0` |
| `tp_gemm_rs_tf32_512x2048x1024` | `(512, 2048, 1024)` | `64×128×16` / `b=128` | 52.94 ms | **110.5** | 94.0 | (44.3 / 47.1 μs) | **0.85×** | 19.4 | `1.38e-05` (0.37%) | `96` / `0` |
| `tp_gemm_rs_tf32_1024x2048x2048` | `(1024, 2048, 2048)` | `64×128×16` / `b=256` | 53.54 ms | **217.0** | 191.7 | (125.2 / 62.9 μs) | **0.88×** | 39.6 | `2.64e-05` (0.26%) | `96` / `0` |
| `tp_gemm_rs_tf32_2048x4096x4096` | `(2048, 4096, 4096)` | `128×128×16` / `b=216` | 31.88 ms | **1175.1** | 846.8 | (696.8 / 153.9 μs) | **0.72×** | 58.5 | `5.26e-05` (0.19%) | `64` / `0` |

## 3. PKB-TP-3: Certified 1-Sync P2P-Push Ring `AllGather` (`@kcert_ring_allgather_f32`) vs. PyTorch + NCCL

Verified by `ring_allgather_2gpu_protocol_ok` (`CRemoteWrite` direct push into peer output buffer, 1 single `.sys` sync boundary for `W = 2`, 4× ILP `vector<4xf32>`, single-CTA `SettleCta` fast path at 64 KB with `MEMBAR.GPU = 0`).

| Case | Payload | Launch | Emit+Check | KCert Push (μs) | PyTorch+NCCL (μs) | Speedup | KCert BusBW | Bit-Exact vs Ref |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| `ag_64KB` | 64 KB | `1×128` (SettleCta) | 0.70 ms | **45.6** | 36.4 | **0.80×** | 0.7 GB/s | `True` |
| `ag_1MB` | 1024 KB | `108×256` (coop) | 0.92 ms | **24.8** | 34.4 | **1.38×** | 21.1 GB/s | `True` |
| `ag_16MB` | 16384 KB | `108×256` (coop) | 0.83 ms | **68.5** | 107.8 | **1.57×** | 122.5 GB/s | `True` |

## 4. PKB-TP-4 & PKB-TP-5: Certified `BK=32` Swizzled-SMEM Fused Kernels (`MultiGpuFusedKernels.v`) vs. PyTorch TF32 + NCCL

Verified by `tp_gemm_rs_tf32_bk32_labelled_text_certified`, `tp_allgather_gemm_tf32_labelled_text_certified`, and `tp_gemm_allreduce_rmsnorm_tf32_labelled_text_certified` (all `Closed under the global context`, `stack_bytes = 0`, `local_bytes = 0`, `validate_ptx` PASS).

| Certified Kernel & Shape | Config | Emit+Check | KCert Latency (TFLOPS/GPU) | PyTorch TF32 + NCCL | Speedup | Max Abs Err vs TF32 Ref | SASS Audit |
| --- | --- | ---: | ---: | ---: | ---: | ---: | --- |
| **`tp_gemm_rs_tf32_bk32`** `1024×2048×2048` | `64×128, BK=32, b=216` | 117.09 ms | **175.7 μs** (48.9 TF) | 189.7 μs | **1.08×** | `2.67e-05` | `192 HMMA`, `MEMBAR.GPU = 0` |
| **`tp_gemm_rs_tf32_bk32`** `2048×4096×2048` | `128×128, BK=32, b=216` | 302.57 ms | **461.2 μs** (74.5 TF) | 510.5 μs | **1.11×** | `2.95e-05` | `512 HMMA`, `MEMBAR.GPU = 0` |
| **`tp_gemm_rs_tf32_bk32`** `2048×4096×4096` | `128×128, BK=32, b=216` | 304.72 ms | **842.8 μs** (81.5 TF) | 851.1 μs | **1.01×** | `5.73e-05` | `512 HMMA`, `MEMBAR.GPU = 0` |
| **`tp_allgather_gemm_tf32`** `1024×2048×2048` | `64×128, BK=32, b=216` | 113.16 ms | **175.2 μs** (49.0 TF) | 198.9 μs | **1.14×** | `2.44e-05` | `192 HMMA`, `MEMBAR.GPU = 0` |
| **`tp_allgather_gemm_tf32`** `2048×4096×4096` | `128×128, BK=32, b=216` | 293.02 ms | **836.9 μs** (82.1 TF) | 873.5 μs | **1.04×** | `4.17e-05` | `512 HMMA`, `MEMBAR.GPU = 0` |
| **`tp_gemm_allreduce_rmsnorm_tf32`** `512×2048×1024` | `b=108` | 344.46 ms | **98.0 μs** (21.9 TF) | 124.7 μs | **1.27×** | `1.26e-05` (`bit_eq=True`) | `512 HMMA`, `MEMBAR.SYS = 2` |
| **`tp_gemm_allreduce_rmsnorm_tf32`** `1024×2048×2048` | `b=128` | 309.28 ms | **233.7 μs** (36.8 TF) | 239.0 μs | **1.02×** | `2.47e-05` (`bit_eq=True`) | `512 HMMA`, `MEMBAR.SYS = 2` |
| **`tp_gemm_allreduce_rmsnorm_tf32`** `2048×4096×4096` | `b=216` | 310.61 ms | **1002.4 μs** (68.6 TF) | 1019.1 μs | **1.02×** | `5.31e-05` (`bit_eq=True`) | `512 HMMA`, `MEMBAR.SYS = 2` |

## 5. Verification & Hardware Hygiene
- All cubins compiled strictly from extracted Rocq emitters (`outputs/public/multigpu_core`) → `mlir-opt 22.1.8` → `validate_ptx` → `ptxas 12.3 (-arch=sm_80 -O3 --fmad=false)` with signed `build.json` receipts, `stack_bytes = 0`, `local_bytes = 0`, and `cuobjdump --dump-sass` verification.
- Every benchmark ran across 50–200 back-to-back GPU launches using `SignalEpochManager` with **zero host sync and zero signal-buffer reset** (`P_M2` `launch_gen_epoch_separation`).
