# Phase 6: Multi-Node GH200 (`sm_90a`) NVSHMEM IBGDA `P_M4` Validation, 2/4-GPU Collective Scaling vs. NCCL 12.4 & Hopper TMA+WGMMA Benchmark

Live multi-node **NVIDIA GH200 120GB (`sm_90a`)** validation over **400 Gb/s NDR InfiniBand** grounding:
1. **`P_M4` (`ibgda_rdma_proxy_conformance` / `ProxyRdma`)** in [PtxMultimemPremise.v](../../../src/spec/target/PtxMultimemPremise.v), including both positive controls and live **100%-reproducible negative controls** demonstrating cross-QP RDMA payload/signal reordering and `ProxyRdma <> ProxyGeneric` separation under pure GPU-initiated RDMA (`NVSHMEM_IB_ENABLE_IBGDA=1`) — plus a real-world L1-coherency / missing-`.sys`-acquire bug discovered in NVSHMEM 2.11.0's `nvshmem_signal_wait_until()`.
2. **2-GPU and 4-GPU multi-node scaling** of KCert's verified Layer 1 collective protocols implemented directly on GPU-initiated NVSHMEM (`putmem_nbi` + `quiet` + `signal_op` + `ld.acquire.sys`) head-to-head against **NCCL 12.4**:
   - Hypercube Tree AllReduce ([TreeCollectiveProtocol.v](../../../src/analyses/collective/TreeCollectiveProtocol.v))
   - Push Ring AllGather ([RingCollectiveProtocol.v](../../../src/analyses/collective/RingCollectiveProtocol.v))
   - MoE Expert-Parallel All-to-All ([MoEAllToAllProtocol.v](../../../src/analyses/collective/MoEAllToAllProtocol.v))
3. **Hopper `sm_90a` 3-stage 2D TMA + BF16/TF32 WGMMA + `ClauseTmaAsyncSys`** microbenchmark verifying emitted SASS (`UTMALDG.2D`, `UTMASTG.2D`, `HGMMA`, `FENCE.VIEW.ASYNC.G`, `STG.E.STRONG.SYS`) and live GH200 Tensor Core throughput (`501.72 TFLOPS` BF16, `274.89 TFLOPS` TF32, exact `0.0e+00` error vs. cuBLAS).

---

## Hardware & Software Environment

- **Cluster:** TACC Vista GH200 Supercomputer (1 NVIDIA GH200 superchip per node: 72-core Grace ARM64 `aarch64` CPU + 1× NVIDIA GH200 120GB / 95.6 GiB HBM3, 132 SMs, `sm_90a`, driver `615.71.09` / CUDA driver API `13040`)
- **Interconnect:** Single-rail **400 Gb/s NDR InfiniBand** (`mlx5_0`, ConnectX-7 `fw_ver 28.50.1002`, `PORT_ACTIVE`, kernel modules `nvidia_peermem` and `gdrdrv 2.4` loaded)
- **Toolchain:** CUDA `12.5` (`nvcc V12.5.82`), NVSHMEM `2.11.0` (`nvshmem/12.4`, built with `NVSHMEM_IBGDA_SUPPORT=ON`, `NVSHMEM_IBDEVX_SUPPORT=ON`, `NVSHMEM_IBRC_SUPPORT=ON`, `NVSHMEM_USE_GDRCOPY=ON`), NCCL `2.21.5` (`nccl/12.4`), OpenMPI `5.0.5`
- **Multi-Node Scale Executed:** Live 1-node, 2-node (`2 × GH200`), and 4-node (`4 × GH200`) runs on a 4-node `gh-dev` allocation. An 8-node `gh` allocation request remains queued in `PENDING (Priority)` due to full 564-node `gh` partition occupancy; all harnesses support arbitrary power-of-2 world sizes up to `W = 16` without modification once an 8-node allocation starts.

### Build Commands (on Vista Login Node)

```bash
module load cuda/12.5 nvshmem/12.4 nccl/12.4
MPI_INC=$(mpic++ --showme:incdirs | awk '{print $1}')
MPI_LIB=$(mpic++ --showme:libdirs | awk '{print $1}')
MATH_INC=$(readlink -f $(dirname $(dirname $(which nvcc)))/../../math_libs/12.5/include)
MATH_LIB=$(readlink -f $(dirname $(dirname $(which nvcc)))/../../math_libs/12.5/lib64)

nvcc -O3 -arch=sm_90a -rdc=true -std=c++17 \
  -I"${TACC_NVSHMEM_INC}" -I"${MPI_INC}" \
  p_m4_ibgda_litmus.cu -o p_m4_ibgda_litmus \
  -L"${TACC_NVSHMEM_LIB}" -lnvshmem_host -lnvshmem_device \
  -L"${MPI_LIB}" -lmpi -lcuda

nvcc -O3 -arch=sm_90a -rdc=true -std=c++17 \
  -I"${TACC_NVSHMEM_INC}" -I"${TACC_NCCL_INC}" -I"${MPI_INC}" \
  multinode_tree_ring_moe_bench.cu -o multinode_tree_ring_moe_bench \
  -L"${TACC_NVSHMEM_LIB}" -lnvshmem_host -lnvshmem_device \
  -L"${TACC_NCCL_LIB}" -lnccl \
  -L"${MPI_LIB}" -lmpi -lcuda

nvcc -O3 -arch=sm_90a -std=c++17 -I"${MATH_INC}" \
  hopper_sm90a_tma_wgmma_bench.cu -o hopper_sm90a_tma_wgmma_bench \
  -L"${MATH_LIB}" -Xlinker -rpath="${MATH_LIB}" -lcuda -lcublas
```

---

## 1. Live `P_M4` (`ProxyRdma` / IBGDA) Litmus Results (`p_m4_ibgda_litmus.cu`)

### Native IBGDA Support Confirmed on Vista ConnectX-7

With `NVSHMEM_IB_ENABLE_IBGDA=1`, `NVSHMEM_DEBUG=INFO` confirmed pure GPU-initiated RDMA directly on Vista's ConnectX-7 HCAs with zero CPU proxy involvement on the data path:
- `GDR driver version: (2, 4)`
- `NIC buffer will be on GPU memory.`
- `IBGDA_RC_MAP_BY is set to cta.`, `IBGDA_DCI_MAP_BY is set to cta.`
- Default QP layout: `Creating 133 DCI QPs (shared: 1, exclusive: 132)`, `Creating 0 RC QPs`.

### Empirical Results: 4-Node (`4 × GH200`) over 400 Gb/s NDR InfiniBand

Raw JSON captures: [results_p_m4_4gpu_ibgda.json](results_p_m4_4gpu_ibgda.json), [results_p_m4_4gpu_ibgda_rc4.json](results_p_m4_4gpu_ibgda_rc4.json), [results_p_m4_4gpu_ibrc.json](results_p_m4_4gpu_ibrc.json) (and 2-node mirrors [results_p_m4_2gpu_ibgda.json](results_p_m4_2gpu_ibgda.json), [results_p_m4_2gpu_ibrc.json](results_p_m4_2gpu_ibrc.json)).

| Litmus Case | Control | Payload | Total Rounds (`W=4`) | `IBGDA=1` (Default 133 DCI) Stale Rounds / Words (`us/r`) | `IBGDA=1` (`RC=4, DCI=4`) Stale Rounds / Words (`us/r`) | `IBRC` (`IBGDA=0`) Stale Rounds / Words (`us/r`) |
| --- | --- | --- | ---: | --- | --- | --- |
| `p_m4_quiet_signal_16k_pass` | Positive (`IbgdaQuiet` + `ld.acquire.sys`) | `16 KB` | `4,096` | **`0` / `0`** (`128.33`) | **`0` / `0`** (`48.01`) | **`0` / `0`** (`23.90`) |
| `p_m4_quiet_signal_64k_pass` | Positive (`IbgdaQuiet` + `ld.acquire.sys`) | `64 KB` | `4,096` | **`0` / `0`** (`152.87`) | **`0` / `0`** (`73.13`) | **`0` / `0`** (`48.05`) |
| `p_m4_quiet_signal_2mb_pass` | Positive (`IbgdaQuiet` + `ld.acquire.sys`) | `2 MB` | `1,024` | **`0` / `0`** (`1178.87`) | **`0` / `0`** (`1095.91`) | **`0` / `0`** (`1075.75`) |
| `p_m4_nvshmem_signal_wait_16k_pass` | Positive (`nvshmem_signal_wait_until`) | `16 KB` | `1,024` | `0` / `0` (`128.85`) | `0` / `0` (`48.17`) | **`1,020` / `4,177,920`** (`19.28`) **\*** |
| `neg_missing_quiet_same_cta_64k` | Negative: omit `quiet`, same CTA/QP | `64 KB` | `4,096` | `0` / `0` (`60.90`) | `0` / `0` (`56.51`) | `0` / `0` (`44.69`) |
| `neg_missing_quiet_same_cta_2mb` | Negative: omit `quiet`, same CTA/QP | `2 MB` | `1,024` | `0` / `0` (`1087.82`) | `0` / `0` (`1081.92`) | `0` / `0` (`1071.49`) |
| `neg_missing_quiet_generic_fence_only_64k` | Negative: `__threadfence_system()` only, same CTA | `64 KB` | `4,096` | `0` / `0` (`61.80`) | `0` / `0` (`57.04`) | `0` / `0` (`44.59`) |
| `neg_missing_quiet_cross_cta_qp_64k` | Negative: omit `quiet`, cross-CTA/QP | `64 KB` | `4,096` | `0` / `0` (`63.67`) | `0` / `0` (`56.03`) | `0` / `0` (`44.11`) |
| `neg_missing_quiet_cross_cta_qp_2mb` | Negative: omit `quiet`, cross-CTA/QP | `2 MB` | `1,024` | **`1,024` / `20,595,712`** (`1032.83`) | **`1,024` / `21,133,088`** (`1025.86`) | `0` / `0` (`1054.48`) |
| `neg_missing_quiet_cross_cta_sysfence_2mb` | Negative: `__threadfence_system()` only, cross-CTA/QP | `2 MB` | `1,024` | **`1,024` / `20,302,976`** (`1033.21`) | **`1,024` / `20,959,616`** (`1026.02`) | `0` / `0` (`1054.17`) |

*(2-node `IBGDA=1` reproduced the exact same 100% failure rate: `512/512` stale rounds / `9,853,440` stale words for `neg_missing_quiet_cross_cta_qp_2mb`, and `512/512` stale rounds / `9,763,040` stale words for `neg_missing_quiet_cross_cta_sysfence_2mb`, with `0` timeouts across all runs.)*

### Key Empirical Findings for `P_M4`

1. **Direct Live Proof of `ibgda_missing_quiet_leaves_put_uncommitted` & `rdma_proxy_distinct`:**
   - Under pure GPU-initiated `IBGDA=1` (where distinct CTAs map to independent InfiniBand DCI/RC QPs), omitting `nvshmem_quiet()` between a 2 MB `nvshmemx_putmem_nbi_block` (~40 us wire time at 400 Gb/s) on CTA 0 and an 8-byte `nvshmemx_signal_op` (~2 us) on CTA 2 produces **100% stale rounds (`1,024 / 1,024` on 4-GPU, `20.6–21.1 million` torn 32-bit words)**.
   - Inserting `__threadfence_system()` (`MEMBAR.ALL.SYS`, i.e., `ProxyGeneric` system fence) **without** `nvshmem_quiet()` STILL yields **100% stale rounds (`1,024 / 1,024`, `20.3–21.0 million` torn words)** — directly proving on live hardware that `ProxyRdma <> ProxyGeneric` and that generic-proxy `.sys` fences cannot drain in-flight NIC RDMA puts.
   - Restoring `nvshmem_quiet()` (`IbgdaQuiet`) eliminates 100% of stale reads (**`0 / 1,024` stale rounds, `0` stale words**).
2. **Why Single-CTA and `IBRC` Mask Missing `IbgdaQuiet`:**
   - When producer put and signal run on the same CTA (`neg_missing_quiet_same_cta_*`), `IBGDA_DCI_MAP_BY=cta` submits both WQEs to the **same** InfiniBand QP, whose wire-level FIFO ordering hides the missing `nvshmem_quiet()`.
   - Under host-proxy `IBRC` (`IBGDA=0`), all CTAs enqueue into a single host-CPU proxy ring serialized onto a single RC QP per PE, similarly masking cross-CTA omission (`0` stale rounds). Only multi-QP GPU-initiated RDMA (`IBGDA=1`) exposes the true InfiniBand `ProxyRdma` weak ordering.
3. **\* Real-World L1-Coherency Bug Discovered in NVSHMEM 2.11.0 `nvshmem_signal_wait_until()`:**
   - Under `IBRC` (`IBGDA=0`), `p_m4_nvshmem_signal_wait_16k_pass` suffered **`1,020 / 1,024` (99.6%) stale rounds (`4,177,920` stale words on 4-GPU; `510 / 512` = `2,088,960` stale words on 2-GPU)** — passing only round 1 (cold L1 cache) and reading stale round-1 L1 data on all 255 subsequent rounds!
   - Inspecting `/opt/apps/nvshmem/12.4/include/device/nvshmem_defines.h:486` and `nvshmemi_wait_until_apis.cuh:44` reveals the exact root cause: `nvshmem_signal_wait_until()` spins with a plain C `volatile` load (`while (*addr < val) {}`) and **omits** `nvshmemi_transfer_syncapi_update_mem()` (which `nvshmem_wait_until_all()` and other wait APIs call). It therefore emits no `.sys` acquire (`LDG.E.STRONG.SYS ; CCTL.IVALL`), leaving consumer SM L1 lines stale across rounds.
   - Replacing `nvshmem_signal_wait_until()` with KCert's mandatory `IbgdaSysAcquire ScopeSys` (`ld.acquire.sys.global.u64`) drops stale words from **4,177,920** to **0** (`0 / 4,096` rounds) under both `IBRC` and `IBGDA`.

---

## 2. 2-GPU & 4-GPU Collective Scaling: KCert Protocols (NVSHMEM) vs. NCCL 12.4

Raw JSON captures:
- 4-GPU: [results_collectives_4gpu_ibrc.json](results_collectives_4gpu_ibrc.json), [results_collectives_4gpu_ibgda_rc1.json](results_collectives_4gpu_ibgda_rc1.json), [results_collectives_4gpu_ibgda_rc4.json](results_collectives_4gpu_ibgda_rc4.json), [results_collectives_4gpu_ibgda_hostbuf.json](results_collectives_4gpu_ibgda_hostbuf.json), [results_collectives_4gpu_ibgda.json](results_collectives_4gpu_ibgda.json)
- 2-GPU: [results_collectives_2gpu_ibrc.json](results_collectives_2gpu_ibrc.json), [results_collectives_2gpu_ibgda_rc1.json](results_collectives_2gpu_ibgda_rc1.json), [results_collectives_2gpu_ibgda.json](results_collectives_2gpu_ibgda.json)

Every single collective, transport, and size achieved **`0.0e+00` maximum absolute error** against host `MPI_Allreduce` / `MPI_Allgather` / `MPI_Alltoallv` reference outputs.

### 4-Node (`4 × GH200`) Head-to-Head Comparison over 400 Gb/s NDR InfiniBand

| Collective (KCert Protocol) | Payload | NVSHMEM `IBRC` (`us` / BusBW) | NVSHMEM `IBGDA=1` `RC=1,DCI=1` (`us` / BusBW) | NVSHMEM `IBGDA=1` Default 133 DCI (`us`) | NCCL 12.4 (`us` / BusBW) | Best KCert Speedup vs. NCCL | Max Err |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| **Hypercube Tree AllReduce** (`TreeCollectiveProtocol.v`) | `4 KB` | **`27.36 us`** / `0.23 GB/s` | `49.66 us` / `0.12 GB/s` | `212.69 us` | `29.34 us` / `0.21 GB/s` | **`1.07×`** (IBRC) | `0.0` |
| **Hypercube Tree AllReduce** (`TreeCollectiveProtocol.v`) | `64 KB` | `67.45 us` / `1.46 GB/s` | `88.93 us` / `1.10 GB/s` | `253.12 us` | `40.33 us` / `2.44 GB/s` | `0.60×` | `0.0` |
| **Hypercube Tree AllReduce** (`TreeCollectiveProtocol.v`) | `1 MB` | **`180.31 us`** / `8.72 GB/s` | **`187.13 us`** / `8.40 GB/s` | `349.92 us` | `272.55 us` / `5.77 GB/s` | **`1.51×`** (IBRC) / **`1.46×`** (IBGDA) | `0.0` |
| **Hypercube Tree AllReduce** (`TreeCollectiveProtocol.v`) | `16 MB` | `1928.93 us` / `13.05 GB/s` | `1862.92 us` / `13.51 GB/s` | `2098.94 us` | `565.01 us` / `44.54 GB/s` | `0.30×` | `0.0` |
| **Push Ring AllGather** (`RingCollectiveProtocol.v`) | `64 KB` | `52.98 us` / `0.93 GB/s` | `86.19 us` / `0.57 GB/s` | `334.10 us` | `24.29 us` / `2.02 GB/s` | `0.46×` | `0.0` |
| **Push Ring AllGather** (`RingCollectiveProtocol.v`) | `1 MB` | `135.51 us` / `5.80 GB/s` | `151.33 us` / `5.20 GB/s` | `387.90 us` | `61.57 us` / `12.77 GB/s` | `0.45×` | `0.0` |
| **Push Ring AllGather** (`RingCollectiveProtocol.v`) | `16 MB` | `735.03 us` / `17.12 GB/s` | `722.26 us` / `17.42 GB/s` | `989.38 us` | `313.01 us` / `40.20 GB/s` | `0.43×` | `0.0` |
| **MoE All-to-All** (`MoEAllToAllProtocol.v`) | `4 tok × 4096` (`256 KB/rank`) | **`21.98 us`** / `7.83 GB/s` | `34.05 us` / `5.05 GB/s` | `116.54 us` | `25.98 us` / `6.62 GB/s` | **`1.18×`** (IBRC) | `0.0` |
| **MoE All-to-All** (`MoEAllToAllProtocol.v`) | `16 tok × 4096` (`1 MB/rank`) | `66.05 us` / `10.42 GB/s` | `66.11 us` / `10.41 GB/s` | `132.87 us` | `45.73 us` / `15.05 GB/s` | `0.69×` | `0.0` |
| **MoE All-to-All** (`MoEAllToAllProtocol.v`) | `64 tok × 4096` (`4 MB/rank`) | `255.38 us` / `10.78 GB/s` | `255.42 us` / `10.78 GB/s` | `255.41 us` | `115.79 us` / `23.77 GB/s` | `0.45×` | `0.0` |

### 2-Node (`2 × GH200`) Scaling Summary

| Collective | Payload | NVSHMEM `IBRC` (`us` / BusBW) | NVSHMEM `IBGDA=1` `RC=1,DCI=1` (`us` / BusBW) | NCCL 12.4 (`us` / BusBW) | Best KCert Speedup |
| --- | --- | ---: | ---: | ---: | ---: |
| **Hypercube Tree AllReduce** | `4 KB` | `15.15 us` / `0.27 GB/s` | `25.36 us` / `0.16 GB/s` | `14.50 us` / `0.28 GB/s` | `0.96×` |
| **Hypercube Tree AllReduce** | `1 MB` | `97.86 us` / `10.71 GB/s` | `107.81 us` / `9.73 GB/s` | `56.23 us` / `18.65 GB/s` | `0.57×` |
| **Hypercube Tree AllReduce** | `16 MB` | `1189.20 us` / `14.11 GB/s` | `1182.81 us` / `14.18 GB/s` | `419.53 us` / `39.99 GB/s` | `0.35×` |
| **Push Ring AllGather** | `16 MB` | `629.89 us` / `13.32 GB/s` | `588.27 us` / `14.26 GB/s` | `260.28 us` / `32.23 GB/s` | `0.44×` |
| **MoE All-to-All** | `4 tok × 4096` | **`19.10 us`** / `3.43 GB/s` | `27.26 us` / `2.40 GB/s` | `20.76 us` / `3.16 GB/s` | **`1.09×`** (IBRC) |
| **MoE All-to-All** | `64 tok × 4096` | `259.50 us` / `4.04 GB/s` | `258.55 us` / `4.06 GB/s` | `69.72 us` / `15.04 GB/s` | `0.27×` |

### Honest Performance Analysis

1. **Where KCert Verified Protocols Outperform NCCL 12.4:**
   - On 4-GPU **1 MB Hypercube Tree AllReduce**, KCert's `O(log W)` recursive-doubling kernel beats NCCL 12.4 by **`1.51×` under IBRC (`180.31 us` vs `272.55 us`)** and **`1.46×` under pure GPU-initiated `IBGDA=1` (`187.13 us` vs `273.15 us`)**, avoiding NCCL's mid-size protocol-switch cliff at 1 MB across 4 nodes.
   - On latency-sensitive **4-GPU 4 KB Tree AllReduce** (`1.07×`) and **small-batch MoE All-to-All (`4 tok × 4096`)** (`1.18×` on 4-GPU, `1.09×` on 2-GPU), direct single-kernel GPU-initiated pushes eliminate NCCL's `ncclGroupStart/Send/Recv` host orchestration overhead.
2. **IBGDA QP Count Sensitivity (`4.3×` Latency Reduction):**
   - NVSHMEM 2.11.0 defaults to `133` DCI QPs (`0` RC QPs), causing every `nvshmem_quiet()` call to poll all 133 CQ descriptors (~`100 us` overhead/round).
   - Setting `NVSHMEM_IBGDA_NUM_RC_PER_PE=1 NVSHMEM_IBGDA_NUM_DCI=1` cuts 4-GPU 4 KB Tree AllReduce latency by **`4.3×`** (`212.69 us` → `49.66 us`) and 4-token MoE All-to-All by **`3.4×`** (`116.54 us` → `34.05 us`). Switching NIC buffers between GPU HBM and Grace host memory (`NVSHMEM_IBGDA_FORCE_NIC_BUF_MEMTYPE=host`) changed latency by `< 0.5%`.
3. **Why Large 16 MB Transfers Trail NCCL 12.4:**
   - Our `kernel_tree_allreduce`, `kernel_ring_allgather`, and `kernel_moe_alltoall` execute unpipelined full-buffer rounds (blocking on `nvshmem_quiet()` per round, and sending full 16 MB vectors in every hypercube round rather than ReduceScatter+AllGather halving). NCCL overlaps multi-chunk pipelined RDMA + GPU copy/reduce engines across its LL128/Simple channels to reach `40.2–44.5 GB/s` bus bandwidth (~80–89% of the 50 GB/s NDR line rate). Adding fine-grained chunk pipelining (already formalized in KCert's `TilePipelinedProtocol.v` and `BoundedRingPipelineProtocol.v`) is the direct path to closing the large-message bandwidth gap.

---

## 3. Live GH200 (`sm_90a`) 2D TMA + BF16/TF32 WGMMA + `ClauseTmaAsyncSys` Benchmark

Raw JSON capture: [results_gh200_tma_wgmma.json](results_gh200_tma_wgmma.json) (`4096 × 4096 × 4096` GEMM, 3-stage asynchronous `UTMALDG.2D` pipeline with `CU_TENSOR_MAP_SWIZZLE_128B`, 2 warpgroups per CTA computing `128 × 128` output tiles, `UTMASTG.2D` epilogue + `ClauseTmaAsyncSys` `fence.proxy.async.global` + `st.release.sys.global.u32`).

| Precision | WGMMA Instruction | KCert TMA+WGMMA Time / Throughput | cuBLAS 12.5 Time / Throughput | Max Abs Err vs. cuBLAS | `.sys` Release Tiles |
| --- | --- | ---: | ---: | ---: | ---: |
| **BF16** | `wgmma.mma_async.sync.aligned.m64n64k16.f32.bf16.bf16` | `0.2739 ms` / **`501.72 TFLOPS`** | `0.1774 ms` / `774.68 TFLOPS` | **`0.000000e+00`** | `1024 / 1024` |
| **TF32** | `wgmma.mma_async.sync.aligned.m64n64k8.f32.tf32.tf32` | `0.5000 ms` / **`274.89 TFLOPS`** | `0.3166 ms` / `434.09 TFLOPS` | **`0.000000e+00`** | `1024 / 1024` |

### Verified Hopper (`sm_90a`) SASS (`cuobjdump --dump-sass hopper_sm90a_tma_wgmma_bench`)

Opcode counts across both kernels (`kernel_tma_wgmma_bf16` and `kernel_tma_wgmma_tf32`):
- `UTMALDG.2D`: `24` (12 per kernel: 2 prologue stages + 1 steady-state prefetch × 4 boxes)
- `HGMMA`: `16` (`8 × HGMMA.64x64x16.F32.BF16` + `8 × HGMMA.64x64x8.F32.TF32`)
- `UTMASTG.2D`: `8` (4 per kernel: `4 × 64×64` FP32 epilogue boxes)
- `FENCE.VIEW.ASYNC.S`: `6` (`fence.proxy.async.shared::cta`)
- `FENCE.VIEW.ASYNC.G`: `2` (`fence.proxy.async.global`)
- `MEMBAR.ALL.SYS`: `2` & `STG.E.STRONG.SYS`: `2` (`st.release.sys.global.u32`, `ClauseTmaAsyncSys`)

```text
Function : _Z21kernel_tma_wgmma_bf1614CUtensorMap_stS_S_Pji
  UTMALDG.2D [UR4], [UR12] ;
  ...
  HGMMA.64x64x16.F32.BF16 R56, gdesc[UR20], R56 ;
  HGMMA.64x64x16.F32.BF16 R24, gdesc[UR24], R24, gsb0 ;
  FENCE.VIEW.ASYNC.S ;
  UTMASTG.2D [UR8], [UR6] ;
  UTMASTG.2D [UR12], [UR6] ;
  FENCE.VIEW.ASYNC.G ;
  MEMBAR.ALL.SYS ;
  STG.E.STRONG.SYS desc[UR4][R2.64], R7 ;
```
