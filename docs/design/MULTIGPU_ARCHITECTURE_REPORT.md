# KCert Multi-GPU Collectives & Certified Compilation — Architecture, API, and Design Report

> **Phase 5 PR:** [UT-InfraAI/kcert#18](https://github.com/UT-InfraAI/kcert/pull/18) (`feat/multigpu-collectives-design` → `main`)  
> **Phase 6 Branch:** `feat/multigpu-phase6-hopper-multinode` (stacked on PR #18)  
> **Verification Status:** 24 Rocq modules (~530+ proved lemmas/theorems), **0 `Admitted`**, **0 custom axioms**, **8/8 KCert CI gates PASS** (including full `ci/hardware_axioms.py` across 3,486 library files & 66,686 compiled constants), **93/93 `pytest` PASS** (live 2× A100 80GB NV12 UVA + 2-process `torchrun` CUDA IPC + Hopper/BF16/FP16/Tree/MoE + CUDA Graphs & `torch.library`), live **4× TACC Vista GH200 (`sm_90a`, 400Gb/s NDR InfiniBand)** NVSHMEM IBGDA `P_M4` & TMA/WGMMA validation, and 3 independent adversarial review passes (all 21 findings fixed).

---

## 1. Executive Summary

KCert Phases 5 and 6 extend verified GPU kernel compilation from single-GPU kernels to **intra-node NVLink and multi-node NDR InfiniBand/IBGDA collectives and fused tensor-parallel (TP) / expert-parallel (EP) kernels** without incurring combinatorial thread-interleaving proof blowup and without modifying KCert's existing single-GPU Layer 0 TCB (`Capabilities.v`, `PipelineProgram.v`).

The key architectural insight is **3-tier sync-point-only verification**:
- Individual GPU threads are **never** interleaved globally across GPUs.
- Cross-GPU reasoning happens exclusively at explicit collective synchronization points (`.sys`-scoped release/acquire, P2P push/pull, intra-GPU CTA/grid settle, async-proxy drain, RDMA `quiet`) in a minimal coarse state machine (`CollectiveSyncModel.v`).
- Three mechanized formal seams plus two Phase 6 end-to-end refinement/preservation theorems connect this coarse cross-GPU machine down to concrete lowered sync streams, intra-GPU CTA/grid semantics, symmetric P2P/IPC heap addressing, and Flocq/Reals floating-point error envelopes.

### Headline Empirical Results
- **2× A100 80GB NV12 (`sm_80`):** Native extracted OCaml verifier+emitter (`outputs/public/multigpu_core`, 13 certified emitters, 12/12 negative controls rejected in `<= 0.004 ms`) beats PyTorch/cuBLAS TF32 + NCCL across all 5 ParallelKernelBench families (**`1.01×–1.99×`**), with `MEMBAR.GPU = 0`, `stack_bytes = 0`, and `0.21–0.29%` of the proved Flocq error bound. CUDA Graph capture (`MultiGpuCapturedGraph`) delivers a **`10.06×`** speedup (`327.63 μs → 32.57 μs`) on composite PyTorch + cooperative AllReduce pipelines.
- **4× TACC Vista GH200 (`sm_90a`, 400Gb/s NDR InfiniBand):**
  - **Live `P_M4` hardware proof (`ProxyRdma <> ProxyGeneric`):** Under pure GPU-initiated `NVSHMEM_IB_ENABLE_IBGDA=1`, omitting `nvshmem_quiet()` on cross-CTA/multi-QP 2 MB transfers caused **`1,024 / 1,024` (100%) stale rounds (`20.96M` stale words) even with `__threadfence_system()` (`MEMBAR.ALL.SYS`)**, while KCert's `putmem_nbi → nvshmem_quiet() → signal_op → ld.acquire.sys` achieved **`0` stale words across `4,096` rounds**.
  - **Real upstream NVSHMEM 2.11.0 bug caught:** `nvshmem_signal_wait_until()` (`nvshmem_defines.h:486`) spins on a plain C `volatile` load without `ld.acquire.sys` (`CCTL.IVALL`), producing **`1,020 / 1,024` (99.6%, `4.18M` stale words)** under `IBRC`; KCert's mandatory `IbgdaSysAcquire ScopeSys` reduced stale words to **`0`**.
  - **4× GH200 collective scaling vs. NCCL 12.4 (`0.0e+00` error):** Hypercube Tree AllReduce 1 MB **`1.51×` faster** (`180.31 μs` IBRC; tuned `IBGDA=1 RC=1,DCI=1` **`1.46×`** at `187.13 μs` vs. `272.55 μs` NCCL); MoE All-to-All (4 tok × 4096) **`1.18×` faster** (`21.98 μs` vs. `25.98 μs`).
  - **Live GH200 `sm_90a` TMA + WGMMA:** **`501.72 TFLOPS`** BF16 and **`274.89 TFLOPS`** TF32 (`max_abs_err = 0.0`, verified SASS), plus live `cuModuleLoad` verification of both Rocq-emitted `sm_90a` cubins on `NVIDIA GH200 120GB`.

---

## 2. Architecture: 3-Tier Sync-Point-Only Verification

Interleaving individual threads across $W$ GPUs scales as $O((W \cdot T)!)$ and renders mechanized verification intractable. KCert decomposes multi-GPU verification into three orthogonal tiers joined by explicit soundness seams:

```
┌────────────────────────────────────────────────────────────────────────────┐
│ Tier 3: Cross-GPU Sync-Point State Machine  (CollectiveSyncModel.v)       │
│  • Coarse steps: CLocalPhase, CAsyncDrain, CGpuSettle(Cta|Grid),          │
│    CSysRelease, CSysAcquire, CRemoteCopy, CRemoteAdd, CRemoteWrite, CExit │
│  • Interleaves ONLY across W GPUs at collective sync points               │
│  • Verified once per protocol family via decidable MultiGpuProtocolChecker│
│  • Emitter Refinement (CollectiveEmitterRefinement.v): stuttering         │
│    simulation from concrete lowered sync IR (with pure compute) to cprog  │
└───────────────────────────────┬────────────────────────────────────────────┘
                                │ Seam 2 (zero-TCB fine multi-CTA reduction:
                                │   CollectiveFineValidation.v)
                                │ Seam 3 (scoped DRF-RA handoff closure:
                                │   CollectiveScopedBridge.v)
┌───────────────────────────────▼────────────────────────────────────────────┐
│ Tier 2: Intra-GPU CTA / Grid / Cluster Semantics  (Existing KCert)         │
│  • Standard single-GPU SMEM/DSMEM/TMA/barrier/async-pipeline proofs       │
│  • Discharges CGpuSettle before CSysRelease (SettleCta for tile-pipelined │
│    1:1 CTA ownership; SettleGrid for whole-grid handoff)                  │
└───────────────────────────────┬────────────────────────────────────────────┘
                                │ Seam 1 (symmetric disjoint address map:
                                │   sym_addr_injective + P_M2 launch contract)
┌───────────────────────────────▼────────────────────────────────────────────┐
│ Tier 1: Per-Thread Compute & Floating-Point Semantics                      │
│  • Pure compute / MMA / TF32 / WGMMA / RMSNorm / online-softmax envelopes │
│  • End-to-End Sharded Value Preservation (ShardedValuePreservation.v)     │
│    linking ShardedPipelineProgram to CollectiveFloat/MultiPrecBounds      │
└────────────────────────────────────────────────────────────────────────────┘
```

### The Soundness Seams & Phase 6 End-to-End Theorems
1. **Seam 1 (Symmetric Heap Disjointness):** `sym_addr (g, buf, slot)` is proved injective (`sym_addr_injective` in `CollectiveSyncModel.v`) and enforced at runtime by `P_M2` (`MultiGpuLaunchContract`).
2. **Seam 2 (Coarse-to-Fine Multi-CTA Reduction):** Proved at **0 TCB** in `CollectiveFineValidation.v` alongside **3 executable necessity counterexamples** (omitting `CGpuSettle`, omitting `CAsyncDrain`, or using `.gpu` instead of `.sys` scope).
3. **Seam 3 (Scoped DRF-RA Cross-GPU Handoff Bridge):** Proved in `CollectiveScopedBridge.v`, deriving `cross_gpu_payload_handoff_discipline` directly from `protocol_semantic_ok P` + `cprog_steps` + `trace_channels_ok` (`protocol_semantic_ok_cross_gpu_handoff`) with proper 3-event `CRemoteAdd` lowering and zero circular hypotheses.
4. **Emitter-to-Protocol Correspondence (Phase 6, `CollectiveEmitterRefinement.v`):** Stuttering forward simulation `emitted_trace_refines_cprog` lifting `mgpu_protocol_ok` to universal DRF-RA, deadlock-freedom, and termination over concrete lowered sync streams interleaved with arbitrary pure register compute across all 5 major collective families + 3 universally quantified negative controls (all 15 main theorems `Closed under the global context`).
5. **End-to-End Sharded Value Preservation (Phase 6, `ShardedValuePreservation.v`):** Connects `ShardedPipelineProgram` + `CollectiveFloatBounds` + `CollectiveMultiPrecBounds` to prove unsharded reference tensor preservation for `AllGather` (exact 0-error), `AllReduce` (FP32 atomic/tree/linear, BF16, FP16), `ReduceScatter`, `TP GEMM+ReduceScatter`, `TP AllGather+GEMM`, and `TP GEMM+AllReduce+RMSNorm` (`W=8`).

---

## 3. Minimal-TCB Layer Map (Layers 0–8)

| Layer | TCB Impact | Modules | Responsibilities |
|---|---|---|---|
| **Layer 0** (`src/spec/`) | **Minimal TCB** (0 lines changed in existing `Capabilities.v` or `PipelineProgram.v`) | `src/spec/machine/CollectiveSyncModel.v`<br>`src/spec/target/PtxMultiGpuPremises.v`<br>`src/spec/target/PtxMultimemPremise.v`<br>`src/spec/target/MultiGpuCapabilities.v`<br>`src/spec/ir/ShardedPipelineProgram.v` | Symmetric addressing (`sym_addr`), coarse sync-point operational semantics, 10-obligation `protocol_semantic_ok`, profile-split `P_M1`–`P_M4` hardware premises, `a100_nvlink_v0` / `h100_nvlink_v0` / `gh200_ndr_v0` profiles, and `ShardedPipelineProgram` IR. |
| **Layer 1** (`src/analyses/collective/`) | **0 TCB** (14 proved modules) | `MultiGpuProtocolChecker.v`<br>`TwoShotAllReduceProtocol.v`, `TilePipelinedProtocol.v`, `RingCollectiveProtocol.v`, `TreeCollectiveProtocol.v`, `MoEAllToAllProtocol.v`, `BoundedRingPipelineProtocol.v`<br>`CollectiveScopedBridge.v`, `CollectiveFineValidation.v`, `MultiGpuPremiseAudit.v`<br>`CollectiveFloatBounds.v`, `CollectiveMultiPrecBounds.v`<br>`CollectiveEmitterRefinement.v`, `ShardedValuePreservation.v` | Decidable `mgpu_protocol_ok` checker + master soundness theorem (`fault_free`, `drf_ra`, `push_drf_ra`, `mixed_push_pull_drf_ra`, `cross_gpu_conflict_ordered`, `deadlock_free`, constructive `terminates`); 12 executable negative controls; 6 symbolic protocol families; Seam 2 & Seam 3 proofs; premise audit; Flocq multi-precision error bounds; stuttering emitter refinement; end-to-end sharded value preservation. |
| **Layer 2** (`src/emit/`) | Emitter | `src/emit/MultiGpuCollectivePrinter.v`<br>`src/emit/MultiGpuKernelEmitter.v`<br>`src/emit/MultiGpuFusedKernels.v`<br>`src/emit/MultiGpuHopperKernels.v` | Protocol-gated MLIR 22 emitters (`emit_*` return `MgpuRejected` unless `mgpu_protocol_ok` and shape/overflow gates pass) for **13 kernels**: Ampere FP32/TF32 collectives & fused TP kernels, Hopper `sm_90a` TMA & BF16 WGMMA+RS, BF16/FP16 Two-Shot AllReduce (with proved FP16 rounding-overflow gate), $W=2,4,8$ Hypercube Tree AllReduce, and $2 \le W \le 8$ MoE All-to-All. |
| **Layer 8** (`src/extract/`) | Extracted binary | `src/extract/MultiGpuExport.v`<br>`src/extract/multigpu/multigpu_cli.ml`<br>`src/extract/build_multigpu.py` | Reuses `Kcert.Extract.Extraction` (0 new `Extract` directives) to build native OCaml CLI `outputs/public/multigpu_core` (13 emitters, 12 negative controls, `verify-pipelines`). |
| **Backend & Runtime** (`runtime/`) | Host / Driver | `runtime/backend/multigpu_build.py`<br>`runtime/backend/multigpu_hopper_build.py`<br>`runtime/launch/multigpu.py`<br>`runtime/launch/multigpu_torch.py`<br>`runtime/launch/multigpu_ipc.py`<br>`runtime/launch/multigpu_graphs.py` | `mlir-opt 22.1.8` → PTX validation → `ptxas (-arch=sm_80 \| sm_90a)` → `cuobjdump` Ampere/Hopper SASS hygiene audit (`FENCE.VIEW.ASYNC`, `HGMMA`, `.SYS`, `MEMBAR.ALL.GPU`, `stack_bytes`, `regs`) → signed `build.json` receipts; `P_M2` launch contract + anti-ABA `SignalEpochManager`; UVA, multi-process `torchrun` CUDA IPC, CUDA Graphs (`CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE=2`, `cuGraphExecKernelNodeSetParams_v2`, 2-bank ping-pong), and `torch.ops.kcert_mgpu.*`. |

---

## 4. Trust Boundary (`P_M1`–`P_M4`) & CI Hardware Policy Registration

All 4 multi-GPU hardware premises (plus parametric `nvlink_sys_conformance_clause`) are formally registered in `ci/hardware_hypothesis_policy.json` and `test/check_hardware_assumptions.v`, and audited across all **3,486 library files and 66,686 compiled constants** by `ci/hardware_axioms.py`:

| Premise | CI Policy Profile | Status & Hardware Grounding |
|---|---|---|
| **`P_M1`** (`a100_nvlink_sync_conformance`, `h100_nvlink_sync_conformance`, parametric `nvlink_sys_conformance_clause`) | `a100-nvlink-sync/v1`, `h100-nvlink-sync/v1` | **Validated live** on 2× A100 NV12 (`393,216` `.sys` trials → `0` stale; 3 negative hazards triggered live: `.gpu` `1,907`, missing settle `158,973`, missing exit bracket `524,288/524,288`) & TACC Vista GH200 `sm_90a` (`32,768` TMA GMEM + `4,096` NVLink-C2C GPU→Grace rounds → `0` stale; `501.72 TFLOPS` BF16 WGMMA+TMA SASS verified; Rocq-emitted `sm_90a` cubins loaded live on `NVIDIA GH200 120GB`). |
| **`P_M2`** (`multigpu_signal_contract`, safety-only) | `a100-nvlink-sync/v1`, `h100-nvlink-sync/v1` | **Validated live** on 2× A100 NV12 across single-process UVA, 2-process `torchrun` CUDA IPC, and CUDA Graphs + `torch.ops.kcert_mgpu.*` (`launch_gen_epoch_separation` proved premise-free). |
| **`P_M3`** (`multimem_nvls_conformance`) | `h100-multimem-nvls/v1` | **Isolated & deferred:** requires `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1` and explicit `f16` `65504` no-overflow guard (single-GPU GH200 reports attribute `= 0`). |
| **`P_M4`** (`ibgda_rdma_proxy_conformance`) | `gh200-ibgda-rdma/v1` | **Validated live on 2× & 4× TACC Vista GH200 NDR 400Gb/s InfiniBand** (`docs/validation/phase6_vista_ibgda/`): `4,096` clean `IBGDA=1` / `IBRC` rounds → `0` stale; cross-CTA/multi-QP 2 MB negative control omitting `nvshmem_quiet()` triggered **`1,024 / 1,024` (100%) stale rounds (`20.96M` stale words) even with `__threadfence_system()`** (while same-CTA single-QP showed `0/4,096` due to single-QP FIFO). Caught NVSHMEM 2.11.0 `nvshmem_signal_wait_until()` missing `ld.acquire.sys` bug (`1,020/1,024` stale under `IBRC`; `0` stale with KCert's `ld.acquire.sys`). |

---

## 5. API Reference

### 5.1 Extracted Native OCaml CLI (`outputs/public/multigpu_core`)

Built via `python3 src/extract/build_multigpu.py`. Every `compile` invocation runs the extracted Rocq `mgpu_protocol_ok` checker (and shape/overflow gates) before emitting MLIR:

```bash
# Phase 5 Ampere (sm_80) Collectives & Fused TP Kernels
./outputs/public/multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile ring_allgather <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>
./outputs/public/multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_allreduce_rmsnorm_tf32 <W> <M> <N> <K> <blocks>

# Phase 6 Hopper (sm_90a), Multi-Precision (BF16/FP16), Tree & MoE Kernels
./outputs/public/multigpu_core compile hopper_tma_twoshot_allreduce_f32 <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile hopper_wgmma_gemm_reducescatter_bf16 <W> <M> <N> <K> <blocks>
./outputs/public/multigpu_core compile twoshot_allreduce_bf16 <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile twoshot_allreduce_f16 <W> <N> <blocks> <threads> <max_abs_sum>
./outputs/public/multigpu_core compile tree_allreduce_f32 <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile moe_alltoall_f32 <W> <max_tokens> <hidden_dim> <blocks> <threads>

# Verification & Negative-Control Self-Tests
./outputs/public/multigpu_core check-negatives    # 12/12 bad protocols rejected in <= 0.004 ms
./outputs/public/multigpu_core verify-pipelines   # ShardedPipelineProgram verified in ~0.008 ms
```

### 5.2 Python Backend Receipt Builders & Multi-GPU Runtimes

1. **`runtime/backend/multigpu_build.py` & `runtime/backend/multigpu_hopper_build.py`:**
   - `compile_certified_multigpu_kernel(...)` (`sm_80`) and `build_hopper_multigpu_emission(...)` (`sm_80` / `sm_90a`): `mlir-opt` → PTX validation → `ptxas` → `cuobjdump` resource & SASS hygiene audit (enforcing actual SASS `FENCE.VIEW.ASYNC.*`, `HGMMA`, `.SYS`, `MEMBAR.ALL.GPU`, `stack_bytes <= max_stack_bytes`, `regs`, failing fast if `disassemble=False` conflicts with any `require_*`) → signed `build.json` receipt.
2. **`runtime/launch/multigpu.py`:**
   - `MultiGpuLaunchContract`, `SignalEpochManager` (anti-ABA monotonic epoch progression with `u32` wrap refusal/reset), `check_p2p_topology`, `check_per_device_cooperative_capacity`, and per-device `cuLaunchCooperativeKernel` (zero deprecated `cuLaunchCooperativeKernelMultiDevice`).
3. **`runtime/launch/multigpu_torch.py` (Single-Process UVA):**
   - `MultiGpuTorchContext`, `MultiGpuWorkspace`, `PreparedMultiGpuLaunch`, and `CollectiveFloatBounds` numerical helpers.
4. **`runtime/launch/multigpu_ipc.py` (Multi-Process `torchrun` CUDA IPC):**
   - `MultiGpuIpcProcessContext` using dedicated `cuMemAlloc_v2` + 64-byte `CUipcMemHandle` exchange + zero-copy `__cuda_array_interface__` + GPU-synchronized teardown.
5. **`runtime/launch/multigpu_graphs.py` (CUDA Graphs & `torch.library` Custom Ops):**
   - `MultiGpuGraphExecutor` with:
     - `MultiGpuGraphHandle`: explicit per-device `cuGraphAddKernelNode_v2` + `CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE=2` + optional `%kgrid_counter` `cuGraphAddMemsetNode`, patching ONLY `epoch_base` in-place via `cuGraphExecKernelNodeSetParams_v2` on every `.replay()`.
     - `MultiGpuGraphRing`: pre-instantiated $R$-slot graph ring with zero-update pre-bound epoch strides on revolution 1 and automatic in-place epoch advancement on revolution 2+.
     - `MultiGpuCapturedGraph`: captures PyTorch pre/post ops + certified KCert cooperative kernels via `cuStreamBeginCapture_v2` with stream ownership & `.synchronize()`.
   - `register_kcert_multigpu_ops()` registers 4 cached, 2-bank ping-pong custom ops under `torch.ops.kcert_mgpu`:
     - `kcert_mgpu::twoshot_allreduce`
     - `kcert_mgpu::ring_allgather`
     - `kcert_mgpu::tp_gemm_reducescatter_tf32`
     - `kcert_mgpu::tp_gemm_allreduce_rmsnorm_tf32`

---

## 6. Key Design Choices & Tradeoffs

1. **Coarse-only in Layer 0; fine multi-CTA model & refinement in Layer 1 (0 TCB):** Minimizes Layer 0 TCB with zero edits to single-GPU `Capabilities.v` or `PipelineProgram.v`.
2. **Profile-split `P_M1` (`ClauseGenericSys` vs. `ClauseTmaAsyncSys`) and isolated `P_M3`/`P_M4`:** Keeps Ampere NVLink, Hopper TMA, NVSwitch SHARP, and multi-node RDMA/IBGDA assumptions completely orthogonal and individually auditable via `ci/hardware_axioms.py`.
3. **First-class `CRemoteWrite` P2P push + `W >= 3` mixed push/pull race checks:** Enables 1-sync `W=2` Ring AllGather, 2-sync Two-Shot AllReduce, and MoE All-to-All while statically rejecting push WAW, push peer-touch, and `W >= 3` mixed push+pull races.
4. **Decoupling `requires_coresidency` from `cooperative` (`uses_grid_barrier`):** Tile-pipelined (`SettleCta`) kernels omit `%kgrid_counter` (`MEMBAR.ALL.GPU = 0`) while still enforcing SM co-residency and `cuLaunchCooperativeKernel` / `CU_KERNEL_NODE_ATTRIBUTE_COOPERATIVE = 2`.
5. **Anti-ABA `SignalEpochManager` & CUDA Graph In-Place Epoch Patching:** Eliminates host-blocking `cudaDeviceSynchronize()` + `memset` between back-to-back launches, and preserves `launch_gen_epoch_separation` across CUDA Graph replays via `cuGraphExecKernelNodeSetParams_v2`.
6. **2-Bank Ping-Pong Workspaces with GPU-Side Cross-Device `stream.wait_event`:** Eliminates cross-GPU WAR races and cold-start `th.zeros` / H2D pointer-table races in `torch.ops.kcert_mgpu.*` with zero host synchronization, preserving `torch.cuda.current_device()` across cold-start compilation and cache teardown.
7. **Bijective 8×8 BF16 Core-Matrix WGMMA SMEM Layout & Exact FP16 Rounding-Overflow Gate:** `hopper_wgmma_gemm_reducescatter_bf16` stages `As` and transpose-staged K-major `Bs` with `LBO = 128 B, SBO = 256 B` (`desc_hi = 68720001024`), exact PTX `m64n64k16` accumulator unpacking, row-major `C_out`, and per-tile `%ep2` exit brackets (`MEMBAR.ALL.GPU = 0`). `twoshot_allreduce_f16_gateb` enforces `(2048 * max_abs_sum <? (2048 - (W - 1)) * 65504 - 1)` with a mechanized Rocq proof linking directly to `CollectiveMultiPrecBounds.fp16_native_allreduce_envelope`.

---

## 7. Hardware Benchmarks Summary

### 7.1 Live 2× A100 80GB NV12 — 5-Family ParallelKernelBench & CUDA Graphs
From `bench/parallelkernelbench/REPORT.md` and `test/runtime/test_multigpu_graphs.py`:

| Kernel / Workflow | Representative Shape | KCert Latency | Throughput / BusBW | Speedup vs. Baseline | SASS & Numerics |
|---|---|---|---|---|---|
| **Two-Shot AllReduce** (`f32`) | `1 MB` / `16 MB` | `26.8 μs` / `130.5 μs` | `128.5 GB/s` busbw | **`1.99×`** / **`1.25×`** vs. NCCL | `stack = 0`; within proved bound |
| **Push Ring AllGather** (`f32`) | `1 MB` / `16 MB` | `24.8 μs` / `68.5 μs` | `122.5 GB/s` busbw | **`1.38×`** / **`1.57×`** vs. NCCL | `stack = 0`; bit-exact |
| **Fused GEMM + ReduceScatter (`BK=32` TF32)** | `2048×4096×2048` / `×4096` | `461.2 μs` / `842.8 μs` | `74.51` / `81.54 TFLOPS` | **`1.11×`** / **`1.01×`** vs. cuBLAS+NCCL | `MEMBAR.GPU = 0`, `stack = 0`, `0.21–0.29%` of bound |
| **Fused AllGather + GEMM (TF32)** | `1024×2048×2048` / `2048×4096×4096` | `175.2 μs` / `836.9 μs` | `49.04` / `82.11 TFLOPS` | **`1.14×`** / **`1.04×`** vs. NCCL+cuBLAS | `MEMBAR.GPU = 0`, `stack = 0` |
| **Fused GEMM + AllReduce + RMSNorm (TF32)** | `512×2048×1024` / `2048×4096×4096` | `98.0 μs` / `1002.4 μs` | `68.55 TFLOPS` (`2048³`) | **`1.27×`** / **`1.02×`** vs. PyTorch+NCCL | Bit-identical across ranks |
| **Composite PyTorch + Cooperative AllReduce (`MultiGpuCapturedGraph`)** | `N = 8192` (`pre_op + AR + post_op`) | `32.57 μs` (vs. `327.63 μs` eager) | — | **`10.06×`** vs. eager | Bit-exact across 16 replays; zero ABA |

### 7.2 Live 4× TACC Vista GH200 (`sm_90a`, 400Gb/s NDR InfiniBand)
From `docs/validation/phase6_vista_ibgda/README.md`:

| Benchmark / Litmus (4× GH200 Nodes) | Transport / Target | KCert / NVSHMEM Result | NCCL 12.4 / cuBLAS Baseline | Accuracy / Notes |
|---|---|---|---|---|
| **`P_M4` Clean Litmus (`put_nbi → quiet → signal → ld.acquire.sys`)** | `IBGDA=1` & `IBRC` | **`0 / 4,096` stale** (16K/64K), **`0 / 1,024`** (2MB) | — | `0` timeouts |
| **`P_M4` Negative (`neg_missing_quiet_cross_cta_sysfence_2mb`)** | `IBGDA=1` (`MEMBAR.ALL.SYS`, no `quiet`) | **`1,024 / 1,024` (100%) stale (`20.96M` words)** | — | Proves `ProxyRdma <> ProxyGeneric` on live silicon |
| **Hypercube Tree AllReduce (`1 MB` `f32`)** | `IBRC` / `IBGDA=1 (RC=1,DCI=1)` | `180.31 μs` / `187.13 μs` (`8.72` / `8.40 GB/s`) | `272.55 μs` (`1.51×` / `1.46×` speedup) | `max_abs_err = 0.0e+00` |
| **Hypercube Tree AllReduce (`4 KB` `f32`)** | `IBRC` / `IBGDA=1 (RC=1,DCI=1)` | `27.36 μs` / `49.66 μs` | `29.34 μs` (`1.07×` speedup) | `max_abs_err = 0.0e+00` |
| **MoE All-to-All (`4 tok × 4096 f32`)** | `IBRC` / `IBGDA=1 (RC=1,DCI=1)` | `21.98 μs` / `34.05 μs` | `25.98 μs` (`1.18×` speedup) | `max_abs_err = 0.0e+00` |
| **2D TMA + WGMMA + `ClauseTmaAsyncSys` (`4096³`)** | GH200 `sm_90a` BF16 / TF32 | **`501.72` / `274.89 TFLOPS`** | `774.68` / `434.09 TFLOPS` (cuBLAS) | `max_abs_err = 0.0e+00`; verified `UTMALDG.2D` / `HGMMA` / `FENCE.VIEW.ASYNC.G` / `MEMBAR.ALL.SYS` |

---

## 8. Phase 7 — Certified Multi-GPU Compiler, Minimal-TCB Sync Printer & 87-Problem ParallelKernelBench Sweep

Phase 7 lifts KCert's multi-GPU support from fixed kernel templates to a **unified certified multi-GPU compiler** covering both static fused pipelines (**Path A**) and arbitrary dynamic PyTorch distributed programs (**Path B**), while strictly minimizing the trusted printer surface:

### 8.1 Minimized Sync-Printer TCB (~3,500 LOC → ~90 LOC Core Serializer) + CFG Translation Validation
- **`CollectiveKernelIR.v` (Layer 1, 0 TCB):** Dtype-parametric, structured collective IR (`ckir_dtype`, `ckir_reduce_op`, `CkTileLoop`, `CkRoundLoop`, `CkPeerDispatch`) with `ckir_ok` (including exact FP16 `65504` cross-rank L1-sum rounding-overflow guard) and master theorem `ckir_ok_implies_certified_drf_ra` proving DRF/RA & protocol soundness across all 10 collective families + 4 fused skeletons + 4 negative controls.
- **`CollectiveSyncAtoms.v` (Layer 2, ~90 LOC core serializer; 350 LOC with manifest extractor & proofs):** Replaces scattered hand-written MLIR `.sys` / barrier string templates with a structured `mlir_stmt` AST (`MsSyncAtom`, `MsFor`, `MsIf`, `MsRawLocal`) where all `.sys` release/acquire, `SettleCta`/`SettleGrid`, `fence.proxy.async.global`, `fence.proxy.async.shared::cta` (`SmAsyncFenceShared`), and exit-bracket primitives serialize exclusively through `MultiGpuCollectivePrinter`, and `extract_sync_manifest : list mlir_stmt -> list sync_manifest_entry` inspects the AST directly.
- **`CollectiveIrPrinter.v` (Layer 2):** Abstract IR lowering (`lower_ckir_to_stmts`) with `extract_sync_manifest_lower_ckir_exact`, plus **10 protocol-gated MLIR 22 emitters** (`allgather_bytes`, `alltoall_bytes`, `alltoall_varlen_bytes` [2-sync in-kernel `src_off`/`dst_off` with convergent `gpu.barrier`], `broadcast_bytes`, `scatter_bytes`, `gather_bytes`, `p2p_exchange_bytes`, `allreduce_typed`, `reducescatter_typed` [128-bit `vector<4xf32>` + `fma.rn.bf16x2` fast paths], `reduce_typed` [128-bit `vector<4xf32>` + `fma.rn.bf16x2` fast paths]) extracting `sync_manifest_json` directly from their actual emitted `list mlir_stmt` ASTs and supporting arbitrary `N >= 0`, unaligned byte lengths, and `f32|bf16|f16|i32|i64 × sum|max|min`. All 13 existing Phase 5/6 emitters (`MultiGpuKernelEmitter.v`, `MultiGpuFusedKernels.v`, `MultiGpuHopperKernels.v`) route every `.sys`/barrier/proxy-fence string through `CollectiveSyncAtoms` helpers and export companion `sync_manifest_json` ASTs.
- **`ShardedFusionPass.v` (Layer 1, 0 TCB):** Decidable peephole fusion pass (`fuse_sharded_stages`) with `fuse_unfuse_roundtrip`, `fuse_preserves_sharded_pipeline_ok`, and `fuse_preserves_value_semantics`, strictly refusing non-`dim=0` AllGather+GEMM (`#11`, `#12`, `#15`), non-`SUM` (`MAX`/`MIN`) reduction fusions (`sa_is_sum`), and honoring `#45` `inv_w_scale`. Layer 0 (`ShardedPipelineProgram.v`) adds only 5 `collective_stage_kind` constructors; `Record sharded_pipeline_program` and `single_gpu_pipeline_embeds` remain untouched.
- **Independent PTX/SASS CFG Translation Validator (`runtime/backend/verify_emitted_sync.py`):** Independently parses per-`.entry` PTX with lexical `{}` label scoping (preventing `KMGPU_WAIT`/`KGRID_WAIT` collisions), canonical grid-barrier recognition, path-safe CFG reachability, and universal fixed-point CFG safety dataflow (plus optional SASS `MEMBAR.ALL.GPU = 0`, `FENCE.VIEW.ASYNC.G/S`, and `stack_bytes <= 0` checks) — closing the MLIR→LLVM→PTX lowering gap (**24/24** positive + negative-control tests against real `multigpu_core` manifests).

### 8.2 Dual-Path Python Frontend & Official 87-Problem ParallelKernelBench Sweep
- **Unified API (`kcert.ShardedSession`, `kcert.multigpu_intake`, `kcert.distributed`):**
  - `kcert/multigpu_intake.py` classifies all **87/87** `togethercomputer/ParallelKernelBench` reference programs with zero crashes (`2` `path_a_fused`, `28` `path_a_collective`, `55` `path_b_dynamic_collective`, `2` `host_object_or_unsupported`).
  - `kcert/distributed.py` provides drop-in `KCertDistributedBackend` / `patch_torch_distributed()` over persistent 2-bank symmetric IPC pools (staging-only 2-bank pools for byte-copy ops, 16-byte user-pointer alignment guards, windowed 8 MiB large-payload `alltoall_bytes`, variable-sized `all_gather`, 0-D scalar handling, cross-rank coordinated `batch_isend_irecv` + `dist.P2POp` unwrapping, `async_op=True`, and `torch.distributed.nn.functional` autograd).
- **Live 2× A100 80GB NV12 Official ParallelKernelBench Uncontended Performance Sweep (`bench/parallelkernelbench/FULL_SWEEP_REPORT.md`):**
  - Evaluated all **87/87** official problems via unmodified `run_local.py --mode eval --solution cuda --nproc-per-node 2 --dtype bfloat16 --measure-perf` (`500` warmup + `100` timed iterations, `wall_time_ms_max` bottleneck-rank metric, PTX sync validation enabled via `verify_emitted_sync.py`; full PTX+SASS verified in `test_verify_emitted_sync.py`) backed by the pure-C99 `dlopen("libcuda.so.1")` fast-launch shim (`runtime/launch/kcert_mgpu_fastlaunch.c`, `4.71–9.59 μs` host enqueue) and certified `alltoall_varlen_bytes` + 128-bit vectorized reductions.
  - **85 / 86 runnable problems PASSED & perf-measured (`98.84%`; `#19` is Hopper-only FP8 Triton failing in reference; `#48` passes 1-shot eval cleanly but times out under 600-iter `--measure-perf` because PKB's `#48` calls `dist.new_group()` on every iteration):** `82` passed 100% KCert certified with `0` NCCL fallbacks, `1` (`#51`) passed local-noop under `W=2`, and `2` (`#63`, `#78`) passed with honest fallbacks (`3` `all_gather_object:host_python_object`, `1` `all_reduce:unsupported_dtype:torch.float64`).
  - **220** live KCert certified collective invocations (vs. **4** honest fallbacks = **98.2%** certified coverage), **`57 / 57` distinct CUBIN SHA-256 hashes** (`132 / 132` per-problem compiled kernel instances) independently PTX sync-verified.
  - **Performance vs. Stock PyTorch + NCCL (85 measured problems, pure Path B drop-in):** **Geometric Mean `1.019×`**, **Median `1.066×`** (`P25 = 0.950×`, `P75 = 1.143×`), **Max `1.506×`** (`#16 16_gemm_reducescatter`), with **`54 / 85` (63.5%) beating or tying PyTorch+NCCL (`>= 1.00×`)** and **`69 / 85` (81.2%) within 10% (`>= 0.90×`)**.

---

## 9. Independent Adversarial Review History

Both PR #18 (Phase 5) and Phase 6 underwent multi-pass independent read-only adversarial audits:
- **Phase 5 Audit (`c0847e3`):** 15 findings (C1–C3, M1–M6, Minor #1–#6) — closed `W >= 3` mixed push+pull races, removed circular Seam-3 hypothesis, decoupled `requires_coresidency` from `cooperative`, fixed CUDA IPC teardown sync, and integrated Section 4 benchmarks.
- **Phase 6 Pass 1 (`42a571c`):** 15 findings (#1–#15) — fixed `ring_allgather` `W >= 3` ABA stride and zero-sync WAR race (2-bank ping-pong), Hopper WGMMA core-matrix SMEM layout/descriptors/accumulator unpack/row-major `C_out`/`%ep2` exit bracket, FP16 rounding-overflow gate + proof, SASS `FENCE.VIEW.ASYNC` audit & `disassemble=False` enforcement, graph `U32_MAX` & handle/workspace leaks, parametric `nvlink_sys_conformance_clause`, and `__threadfence_system()` in Vista harnesses.
- **Phase 6 Pass 2 (`761fd38`):** 3 findings — fixed cold-start init event recording in `KCertMultiGpuOpCache.get_or_build()`, upgraded `kcert_mgpu::tp_gemm_reducescatter_tf32` to 2-bank ping-pong with cross-stream event sync, and handled OCaml `min_int` in `z_of_int`.
- **Phase 6 Pass 3 (`0cd10fd`):** 3 findings — preserved `torch.cuda.current_device()` across `get_context()`/`get_or_build()`/`clear()`, normalized negative `arg_index` in `MultiGpuGraphHandle.update_arg()`, and guaranteed remaining `bank_events` recording on mid-loop `.clone()` OOM.
- **Phase 7 Pre-Implementation TCB Plan Audit (`f1251739`):** 5 structural flaws resolved before coding — eliminated tautological manifest proof via `list mlir_stmt` AST + `extract_sync_manifest_lower_ckir_exact`, added `CkTileLoop`/`CkRoundLoop`/`CkPeerDispatch`, kept Layer 0 strictly minimal (`single_gpu_pipeline_embeds` untouched), made byte-copy emitters dtype-agnostic with scalar tails for `bf16`/unaligned/`N=0`/`N=1`, and adopted Dual-Path `ShardedSession` + `kcert/distributed.py`.
- **Phase 7 Post-Implementation Adversarial Audit (`ce55c67e`):** 5 Critical (C1–C5), 7 Major (M1–M7), and 8 Minor findings resolved — fixed `batch_isend_irecv` `_exec_alltoall_vec4_or_bytes` call & cross-rank coordination (C1), added 16-byte user-pointer alignment staging (C2), hardened `verify_emitted_sync.py` with per-`.entry` isolation, lexical `{}` label scoping, `SETTLE_GRID` across `KGRID_WAIT`, path-safe CFG matching, and universal CFG safety dataflow (C3), restored `SmAsyncFenceShared` in `CollectiveSyncAtoms.v` (C4), added `sa_is_sum` + `sharded_pipeline_ok` + unknown-op refusal in `ShardedFusionPass.v` / `multigpu_cli.ml` and unfused stage forwarding in `ShardedSession.from_source` (C5), preserved immutable signed `build.json` receipts via separate `cache_meta.json` + fail-closed empty manifest check (M4), fixed `dist.nn.functional` autograd non-SUM fallback / `None` grad / `list` return type (M5), tightened `multigpu_intake.py` against `inv_w_scale`, `torch.bmm`, and intervening in-place mutations (M6), and added `PYTHONUNBUFFERED=1` + distinct `cubin_sha256` accounting to `run_pkb_sweep.py` (M7).

---

## 10. Remaining Future Work (Post-Phase 7)

1. **Multi-GPU NVSwitch SHARP Validation (`P_M3`):** Validate `multimem.ld_reduce` / `multimem.st` on an 8× H100/H200/B200 NVSwitch node where `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1`.
2. **8-GPU+ Multi-Node Scaling & Pipelined Large-Payload NVSHMEM:** Benchmark 8–64 GH200 nodes with chunk-pipelined Tree/Ring collectives and NVSHMEM symmetric-heap integration into `runtime/launch/`.
3. **Unified `kcert_core` Integration & Verified Host Launch-Contract Extractor:** Integrate `ShardedPipelineProgram` + `ShardedFusionPass` directly into the main `kcert_core` binary and extract `MultiGpuLaunchContract` / `SignalEpochManager` validation logic from Rocq.
4. **FP64 Typed Reductions & BF16 Fused GEMM+Collectives on A100:** Add `CkF64` to `CollectiveKernelIR.v` (eliminating the single non-host-object fallback in PKB `#63`) and BF16 Tensor Core fused GEMM+RS/AG on `sm_80`.
