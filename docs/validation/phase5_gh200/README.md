# Phase 5B: Hopper / GH200 (`sm_90a`) TMA GMEM Visibility, Grace-Hopper C2C `.sys` Coherency & 2-Node Multi-Node Validation

Live **NVIDIA GH200 120GB (`sm_90a`)** hardware validation evidence for:
- `ClauseTmaAsyncSys` in [PtxMultiGpuPremises.v](../../../src/spec/target/PtxMultiGpuPremises.v) (Hopper TMA GMEM bulk-store completion `cp.async.bulk.commit_group` + `cp.async.bulk.wait_group 0` + `fence.proxy.async.global` before `.sys` release),
- Grace-Hopper NVLink-C2C cross-device `.sys` coherency (GH200 GPU TMA bulk store + `st.release.sys.global.u32` → Grace ARM64 CPU `std::atomic_ref::load(acquire)` / `ldar`),
- Deferred Layer 0 premises `P_M3` (`multimem_nvls_conformance`) and `P_M4` (`ibgda_rdma_proxy_conformance`) formalized with zero custom axioms in [PtxMultimemPremise.v](../../../src/spec/target/PtxMultimemPremise.v), and
- 2-node GH200 multi-node InfiniBand NDR collective validation (`AllReduce`, `ReduceScatter`, `AllGather`) + Hopper TF32 Tensor Core timing.

## Artifacts

- [gh200_hopper_tma_and_multinode_litmus.cu](gh200_hopper_tma_and_multinode_litmus.cu): Self-contained Hopper `sm_90a` + C++20 litmus harness probing device/multicast capabilities, testing `ClauseTmaAsyncSys` positive and negative TMA GMEM store visibility controls across 16 cross-SM producer/consumer CTA pairs (`32,768` trials per mode, `clock64()` watchdog on every spin loop), and validating live Grace-Hopper NVLink-C2C GPU-to-CPU `.sys` coherency across `4,096` rounds.
- [gh200_hopper_litmus_results.json](gh200_hopper_litmus_results.json): Structured live GH200 (`sm_90a`) run record, `cuobjdump --dump-sass` verification summary, and 2-node InfiniBand NDR NCCL collective measurements.

## Hardware & Toolchain

- **GPU:** NVIDIA GH200 120GB (`sm_90a`, compute capability `9.0`, 132 SMs, 95.1 GiB HBM3, 60 MiB L2)
- **Host CPU:** 72-core ARM64 Grace (`Neoverse-V2`, `aarch64`), hardware-coherent NVLink-C2C interconnect
- **Multi-Node Fabric:** 2× GH200 nodes (1 GPU/node) connected via InfiniBand NDR (`mlx5_0`, `PORT_ACTIVE`, 400 Gb/s)
- **Toolchain:** CUDA 12.6 (`nvcc V12.6.20`, driver `13040` / runtime `12060`), GCC 11.5.0 (`-std=c++20`), OpenMPI 5.0.5, NCCL `2.19.3+cuda12.3`
- **Build Command:** `nvcc -O3 -arch=sm_90a -std=c++20 gh200_hopper_tma_and_multinode_litmus.cu -lcuda -o gh200_litmus`

## Device & Multicast Capability Probe (`gh200_capability_probe`)

| CUDA Attribute | Observed GH200 Value | Significance |
| --- | --- | --- |
| `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED` | **`0`** | Single-GPU GH200 superchip node has no NVSwitch multicast domain; directly motivates isolating `P_M3` (`multimem_nvls_conformance`) in [PtxMultimemPremise.v](../../../src/spec/target/PtxMultimemPremise.v) and gating it on `mn_multicast_attr = 1`. |
| `CU_DEVICE_ATTRIBUTE_COOPERATIVE_LAUNCH` | `1` | Supports co-resident cooperative CTA pairs across distinct SMs. |
| `CU_DEVICE_ATTRIBUTE_PAGEABLE_MEMORY_ACCESS` | `1` | Hardware-coherent Grace-Hopper ATS / NVLink-C2C memory access. |
| `CU_DEVICE_ATTRIBUTE_CONCURRENT_MANAGED_ACCESS` | `1` | Concurrent GPU + Grace CPU access to unified memory. |
| `CU_DEVICE_ATTRIBUTE_DIRECT_MANAGED_MEM_ACCESS_FROM_HOST` | `1` | Direct coherent host access over NVLink-C2C. |
| `CU_DEVICE_ATTRIBUTE_HOST_NATIVE_ATOMIC_SUPPORTED` | `1` | Native cross-device atomics between GH200 GPU and Grace CPU. |

## Live GH200 (`sm_90a`) TMA GMEM & NVLink-C2C Results (`gh200_hopper_litmus_results.json`)

| # | Test | Property / Control | Scale | Live GH200 Result |
| --- | --- | --- | --- | --- |
| 1 | `tma_gmem_store_sys_pass` | Positive control (`ClauseTmaAsyncSys`) | 16/16 cross-SM pairs × 2,048 rounds × 4 KB = **32,768 trials** (33,554,432 words) | **0 stale trials, 0 stale words, 0 timeouts**, `13.174 ms` (**PASS**) |
| 2 | `neg_missing_tma_wait_group` | Negative control: omit `cp.async.bulk.wait_group 0` | 32,768 trials (33,554,432 words, 4 KB) | `0` stale trials, `0` stale words, `0` timeouts (`6.109 ms`) — see microarchitecture note below |
| 3 | `neg_missing_tma_proxy_fence_global` | Negative control: omit `fence.proxy.async.global` | 32,768 trials (33,554,432 words, 4 KB) | `0` stale trials, `0` stale words, `0` timeouts (`6.208 ms`) |
| 4 | `neg_missing_tma_proxy_fence_smem` | Negative control: omit `fence.proxy.async.shared::cta` | 32,768 trials (33,554,432 words, 4 KB) | `0` stale trials, `0` stale words, `0` timeouts (`6.208 ms`) |
| 5 | `neg_missing_tma_wait_and_global_fence_4k` | Negative control: omit both `wait_group 0` and `fence.proxy.async.global` | 32,768 trials (33,554,432 words, 4 KB) | `0` stale trials, `0` stale words, `0` timeouts (`6.038 ms`) |
| 6 | `neg_missing_tma_wait_and_global_fence_16k` | Negative control: omit both `wait_group 0` and `fence.proxy.async.global` (16 KB = 128 cache lines) | 32,768 trials (134,217,728 words, 16 KB) | `0` stale trials, `0` stale words, `0` timeouts (`9.329 ms`) |
| 7 | `gh200_c2c_gpu_tma_to_grace_cpu_sys` | Grace-Hopper NVLink-C2C GPU TMA → Grace CPU `ldar` | 4,096 rounds × 4 KB = **4,194,304 words** | **0 stale rounds, 0 stale words, 0 GPU/CPU timeouts**, **`3.863 us/round`** (`15.821 ms`, **PASS**) |

### Honest Microarchitectural Finding on TMA Negative Controls

Direct `cuobjdump --dump-sass` inspection confirmed that the compiler emitted distinct SASS for every negative control—removing `DEPBAR.LE SB0, 0x0` + `CCTL.IVALL` when `cp.async.bulk.wait_group 0` is omitted, removing `FENCE.VIEW.ASYNC.G` when `fence.proxy.async.global` is omitted, and removing `MEMBAR.ALL.CTA` + `FENCE.VIEW.ASYNC.S` when `fence.proxy.async.shared::cta` is omitted. Even so, all five negative controls observed **`0` stale reads** on this GH200 (`sm_90a`) silicon stepping (while cutting runtime from `13.174 ms` to `6.038 ms` on 4 KB tiles).

The SASS explains why: `st.release.sys.global.u32` lowers on Hopper to `MEMBAR.ALL.CTA ; MEMBAR.ALL.SYS ; ERRBAR ; CGAERRBAR ; STG.E.STRONG.SYS`. On this single-GPU GH200 L2 path, `MEMBAR.ALL.SYS` conservatively drains pending SM TMA bulk-store traffic before issuing `STG.E.STRONG.SYS`. Under the PTX ISA async-proxy memory model, however, generic-proxy `st.release.sys` is **not** guaranteed to order `cp.async.bulk.global.shared::cta` without `cp.async.bulk.wait_group 0` + `fence.proxy.async.global` (nor generic SMEM writes before TMA without `fence.proxy.async.shared::cta`). KCert's `ClauseTmaAsyncSys` therefore retains `CAsyncDrain` as a mandatory ISA obligation rather than relying on an undocumented Hopper microarchitectural over-synchronization behavior.

## Observed Hopper (`sm_90a`) SASS & Grace ARM64 Disassembly

1. **Positive Control (`kernel_tma_gmem_store_litmus<MODE_PASS, 1024>`):**
   ```text
   BAR.SYNC.DEFER_BLOCKING 0x0 ;
   MEMBAR.ALL.CTA ;
   FENCE.VIEW.ASYNC.S ;
   UBLKCP.G.S [UR4], [UR13], UR12 ;
   UTMACMDFLUSH ;
   DEPBAR.LE SB0, 0x0 ;
   CCTL.IVALL ;
   FENCE.VIEW.ASYNC.G ;
   DEPBAR.LE SB4, 0x0 ;
   BAR.SYNC.DEFER_BLOCKING 0x0 ;
   MEMBAR.ALL.CTA ;
   MEMBAR.ALL.SYS ;
   ERRBAR ;
   CGAERRBAR ;
   STG.E.STRONG.SYS desc[UR16][R12.64], R7 ;
   ```
   Consumer SM spin & load: `LDG.E.STRONG.SYS` + `CCTL.IVALL`.

2. **Negative Control (`kernel_tma_gmem_store_litmus<MODE_NEG_MISSING_WAIT_AND_GLOBAL_FENCE, 4096>`):**
   ```text
   UBLKCP.G.S [UR4], [UR13], UR12 ;
   UTMACMDFLUSH ;
   MEMBAR.ALL.CTA ;
   MEMBAR.ALL.SYS ;
   STG.E.STRONG.SYS desc[UR16][R12.64], R7 ;
   ```
   (`DEPBAR.LE SB0, 0x0`, `FENCE.VIEW.ASYNC.G`, and post-TMA `BAR.SYNC` are absent.)

3. **Grace ARM64 CPU Consumer (`objdump -d gh200_litmus`):**
   ```text
   ldar w0, [x21]   // std::atomic_ref<uint32_t>::load(std::memory_order_acquire)
   stlr w19, [x22]  // std::atomic_ref<uint32_t>::store(std::memory_order_release)
   ```

## Live 2-Node GH200 Multi-Node NCCL + Hopper TF32 Probe (`2 × GH200` over NDR InfiniBand)

Executed across 2 GH200 nodes (`mlx5_0`, `PORT_ACTIVE`, InfiniBand NDR) with OpenMPI 5.0.5 + NCCL `2.19.3+cuda12.3`:

| Message Size | AllReduce Latency / BusBW (Max Err) | ReduceScatter Latency / BusBW | AllGather Latency / BusBW |
| --- | --- | --- | --- |
| `4 KB` | `14.76 us` / `0.278 GB/s` (`0.0`) | `10.27 us` / `0.199 GB/s` | `10.40 us` / `0.197 GB/s` |
| `1 MB` | `55.25 us` / `18.978 GB/s` (`0.0`) | `37.81 us` / `13.866 GB/s` | `39.53 us` / `13.262 GB/s` |
| `64 MB` | `1559.59 us` / **`43.030 GB/s`** (`0.0`) | `904.49 us` / `37.098 GB/s` | `943.99 us` / `35.545 GB/s` |

- **Hopper TF32 Tensor Core GEMM (`4096 × 4096 × 4096`, `CUBLAS_TF32_TENSOR_OP_MATH`):** `0.720 ms` (**`190.92 TFLOPS`**).

## Deferred Premises Formalized in `PtxMultimemPremise.v`

- **`P_M3` (`multimem_nvls_conformance`):** Models Hopper/Blackwell NVSwitch SHARP `multimem.ld_reduce` and `multimem.st` over `W` ranks with explicit format tag (`MmF32 | MmBF16 | MmF16 | MmS32`), explicit `f16` `65504` no-overflow guard (`mm_f16_no_overflow_guard`), explicit FTZ/underflow term (`mm_ftz_bound`), and `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1` contract precondition (`multimem_nvls_contract_ok`). Proves `multimem_f16_guard_excludes_overflow` and `multimem_nvls_f16_reduce_bounded`.
- **`P_M4` (`ibgda_rdma_proxy_conformance`):** Models multi-node GPUDirect Async / InfiniBand RDMA `IbgdaPutNbi` + `IbgdaQuiet` + `IbgdaSignal` + `IbgdaSysAcquire` with an explicit `ProxyRdma` distinct from `ProxyGeneric` and `ProxyTmaAsync`. Proves `ibgda_quiet_orders_put_before_signal` and the negative separation theorem `ibgda_missing_quiet_leaves_put_uncommitted`.
- Every theorem in `PtxMultimemPremise.v` verifies `Closed under the global context` under Rocq 9.1.1 (`0` custom axioms, `0` `Admitted`, `0` warnings).
