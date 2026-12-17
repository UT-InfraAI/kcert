# KCert Multi-GPU Collectives & Certified Compilation — Architecture, API, and Design Report

> **PR:** [UT-InfraAI/kcert#18](https://github.com/UT-InfraAI/kcert/pull/18) (`feat/multigpu-collectives-design` → `main`)  
> **Commits:** `8a05953` (Phase 5 multi-GPU implementation) + `c0847e3` (independent adversarial review fixes)  
> **Verification Status:** 21 Rocq modules (~490+ proved lemmas/theorems), 0 `Admitted`, 0 custom axioms, 7/7 KCert CI gates PASS, 48/48 `pytest` PASS (live 2× A100 80GB NV12 UVA + 2-process `torchrun` CUDA IPC), live TACC Vista GH200 (`sm_90a`) & 2-node NDR InfiniBand validation.

---

## 1. Executive Summary

KCert Phase 5 extends verified GPU kernel compilation from single-GPU kernels to **multi-GPU NVLink collectives and fused tensor-parallel (TP) compute+collective kernels** without incurring combinatorial thread-interleaving proof blowup and without modifying KCert's existing single-GPU Layer 0 TCB (`Capabilities.v`, `PipelineProgram.v`).

The key architectural insight is **3-tier sync-point-only verification**:
- Individual GPU threads are **never** interleaved globally across GPUs.
- Cross-GPU reasoning happens exclusively at explicit collective synchronization points (`.sys`-scoped release/acquire, P2P push/pull, intra-GPU CTA/grid settle, async-proxy drain) in a minimal coarse state machine (`CollectiveSyncModel.v`).
- Three formal seams connect this coarse cross-GPU machine down to intra-GPU CTA/grid semantics, symmetric P2P/IPC heap addressing, and Flocq/Reals floating-point error envelopes.

On live 2× A100 80GB NV12 hardware, KCert's extracted native OCaml verifier+emitter (`outputs/public/multigpu_core`) compiles certified multi-GPU kernels in ~1.7 ms (rejecting malformed protocols in ≤ 0.003 ms) and beats PyTorch/cuBLAS TF32 + NCCL baselines across all 5 ParallelKernelBench kernel families (`1.01×–1.99×`), with `MEMBAR.GPU = 0`, `stack_bytes = 0`, and measured numerical error at `0.21–0.29%` of the formally proved Flocq bound.

---

## 2. Architecture: 3-Tier Sync-Point-Only Verification

Interleaving individual threads across $W$ GPUs scales as $O((W \cdot T)!)$ and renders mechanized verification intractable. KCert decomposes multi-GPU verification into three orthogonal tiers joined by three soundness seams:

```
┌────────────────────────────────────────────────────────────────────────────┐
│ Tier 3: Cross-GPU Sync-Point State Machine  (CollectiveSyncModel.v)       │
│  • Coarse steps: CLocalPhase, CAsyncDrain, CGpuSettle(Cta|Grid),          │
│    CSysRelease, CSysAcquire, CRemoteCopy, CRemoteAdd, CRemoteWrite, CExit │
│  • Interleaves ONLY across W GPUs at collective sync points               │
│  • Verified once per protocol family via decidable MultiGpuProtocolChecker│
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
│  • Pure compute / MMA / TF32 / RMSNorm / online-softmax envelopes         │
│  • Composed with collective error in CollectiveFloatBounds.v &            │
│    CollectiveMultiPrecBounds.v (Flocq + Reals)                            │
└────────────────────────────────────────────────────────────────────────────┘
```

### The Three Soundness Seams
1. **Seam 1 (Symmetric Heap Disjointness):** `sym_addr (g, buf, slot)` is proved injective (`sym_addr_injective` in `src/spec/machine/CollectiveSyncModel.v`) and enforced at runtime by `P_M2` (`MultiGpuLaunchContract` in `runtime/launch/multigpu.py`), guaranteeing symmetric per-GPU extents and 128-byte aligned non-overlapping signal and payload regions.
2. **Seam 2 (Coarse-to-Fine Multi-CTA Reduction):** Proved at **0 TCB** in `src/analyses/collective/CollectiveFineValidation.v`. Shows that any well-formed fine multi-CTA execution with `CGpuSettle` (`SettleCta` or `SettleGrid`) and `CAsyncDrain` refines the coarse sync-point state machine. Accompanied by **3 executable necessity counterexamples** showing that omitting `CGpuSettle`, omitting `CAsyncDrain`, or using `.gpu` instead of `.sys` scope produces real data races.
3. **Seam 3 (Scoped DRF-RA Cross-GPU Handoff Bridge):** Proved in `src/analyses/collective/CollectiveScopedBridge.v`. Genuinely derives `cross_gpu_payload_handoff_discipline` directly from `protocol_semantic_ok P`, `cprog_steps`, and `trace_channels_ok` (`protocol_semantic_ok_cross_gpu_handoff`) with proper 3-event `CRemoteAdd` lowering and zero circular hypotheses.

---

## 3. Minimal-TCB Layer Map (Layers 0–8)

| Layer | TCB Impact | Modules | Responsibilities |
|---|---|---|---|
| **Layer 0** (`src/spec/`) | **Minimal TCB** (0 lines changed in existing `Capabilities.v` or `PipelineProgram.v`) | `src/spec/machine/CollectiveSyncModel.v`<br>`src/spec/target/PtxMultiGpuPremises.v`<br>`src/spec/target/PtxMultimemPremise.v`<br>`src/spec/target/MultiGpuCapabilities.v`<br>`src/spec/ir/ShardedPipelineProgram.v` | Symmetric addressing (`sym_addr`), coarse sync-point operational semantics, 10-obligation `protocol_semantic_ok`, profile-split `P_M1`–`P_M4` hardware premises, `a100_nvlink_v0` / `h100_nvlink_v0` / `gh200_ndr_v0` capability profiles, and `ShardedPipelineProgram` IR. |
| **Layer 1** (`src/analyses/collective/`) | **0 TCB** (12 proved modules) | `MultiGpuProtocolChecker.v`<br>`TwoShotAllReduceProtocol.v`<br>`TilePipelinedProtocol.v`<br>`RingCollectiveProtocol.v`<br>`TreeCollectiveProtocol.v`<br>`MoEAllToAllProtocol.v`<br>`BoundedRingPipelineProtocol.v`<br>`CollectiveScopedBridge.v`<br>`CollectiveFineValidation.v`<br>`MultiGpuPremiseAudit.v`<br>`CollectiveFloatBounds.v`<br>`CollectiveMultiPrecBounds.v` | Decidable `mgpu_protocol_ok` checker + master soundness theorem (`fault_free`, `drf_ra`, `push_drf_ra`, `mixed_push_pull_drf_ra`, `cross_gpu_conflict_ordered`, `deadlock_free`, constructive `terminates`); 12 executable negative controls; 6 symbolic collective protocol families; Seam 2 & Seam 3 proofs; premise satisfiability/orthogonality audit; FP32/BF16/FP16/FP8/Ring-Attention/RMSNorm Flocq error bounds. |
| **Layer 2** (`src/emit/`) | Emitter | `src/emit/MultiGpuCollectivePrinter.v`<br>`src/emit/MultiGpuKernelEmitter.v`<br>`src/emit/MultiGpuFusedKernels.v` | Protocol-gated MLIR 22 emitters (`emit_*` return `None` unless `mgpu_protocol_ok` returns `true`) for 7 NVLink collective & fused TP kernels. |
| **Layer 8** (`src/extract/`) | Extracted binary | `src/extract/MultiGpuExport.v`<br>`src/extract/multigpu/multigpu_cli.ml`<br>`src/extract/build_multigpu.py` | Reuses `Kcert.Extract.Extraction` (0 new `Extract` directives) to build native OCaml CLI `outputs/public/multigpu_core`. |
| **Backend & Runtime** (`runtime/`) | Host / Driver | `runtime/backend/multigpu_build.py`<br>`runtime/launch/multigpu.py`<br>`runtime/launch/multigpu_torch.py`<br>`runtime/launch/multigpu_ipc.py` | `mlir-opt 22.1.8` → PTX validation → `ptxas 12.3` → `cuobjdump` SASS hygiene audit → signed `build.json` receipts; `P_M2` launch contract + anti-ABA `SignalEpochManager`; single-process PyTorch UVA runtime; multi-process `torchrun` CUDA IPC runtime. |

---

## 4. Trust Boundary (`P_M1`–`P_M4`) & Silicon Litmus Grounding

Phase 5 introduces four explicit, isolated hardware premises (documented in `docs/TRUST_BOUNDARY.md` and audited for satisfiability and orthogonality in `src/analyses/collective/MultiGpuPremiseAudit.v`):

- **`P_M1` (`src/spec/target/PtxMultiGpuPremises.v`) — Profile-Split NVLink `.sys` Sync Conformance:**
  - `a100_nvlink_sync_conformance` (`ClauseGenericSys`): `.sys`-scoped release/acquire (`fence.acq_rel.sys`, `atom.sys.release`, `ld.acquire.sys`) orders generic NVLink stores/loads after `CGpuSettle`.
  - `h100_nvlink_sync_conformance` (adds `ClauseTmaAsyncSys`): Hopper async bulk tensor copies (`cp.async.bulk.tensor`) require `fence.proxy.async.global` + `cp.async.bulk.wait_group 0` before `.sys` release. Proved orthogonal to `ClauseGenericSys`.
- **`P_M2` (`src/spec/target/PtxMultiGpuPremises.v`) — Multi-GPU Launch & Signal Contract (Safety-Only):**
  - Enforces symmetric buffer extents, 128-byte aligned non-overlapping signal/payload regions, peer P2P access, per-device cooperative SM co-residency, and monotonic epoch separation (`launch_gen_epoch_separation`, proved premise-free in Rocq).
- **`P_M3` (`src/spec/target/PtxMultimemPremise.v`) — Deferred NVLS `multimem` Premise:**
  - Isolated separately; requires `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1` and explicit `f16` `65504` no-overflow guard for hardware `multimem.ld_reduce` / `multimem.st`.
- **`P_M4` (`src/spec/target/PtxMultimemPremise.v`) — Deferred Cross-Node RDMA / IBGDA Premise:**
  - Isolated separately; introduces distinct `ProxyRdma` proxy ordering for GPU-initiated RDMA transfers.

### Empirical Silicon Litmus Validation
- **2× A100 80GB NV12 (`docs/validation/phase5_multigpu/`):**
  - **5/5 positive controls PASS:** `393,216` `.sys` release/acquire trials → `0` stale reads.
  - **3/3 negative controls triggered live on silicon:**
    - `.gpu` scope instead of `.sys`: **`1,907` stale reads**.
    - Missing `CGpuSettle` before `.sys` release: **`158,973` stale reads**.
    - Missing exit bracket across back-to-back launches: **`524,288 / 524,288` poisoned reads**.
- **TACC Vista GH200 (`sm_90a`) & 2-Node NDR InfiniBand (`docs/validation/phase5_gh200/`):**
  - Hopper TMA GMEM `ClauseTmaAsyncSys`: `32,768` trials → `0` stale reads (SASS verified).
  - Grace-Hopper NVLink-C2C (GPU TMA → Grace ARM64 `ldar`): `4,096` rounds → `0` stale reads (`3.86 μs/round`).
  - 2-node NDR InfiniBand NCCL baseline: `43.03 GB/s` at 64 MB, `14.76 μs` at 4 KB; Hopper TF32 GEMM `190.92 TFLOPS`.
  - Single-GPU GH200 reports `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 0`, confirming the need to isolate `P_M3`.

---

## 5. API Reference

### 5.1 Layer 0–1 Rocq APIs

- **Coarse Sync-Point Machine (`src/spec/machine/CollectiveSyncModel.v`):**
  - `sym_addr (g : gpu_id) (buf : buf_id) (slot : slot_id)` + `sym_addr_injective`.
  - `cstep`: `CLocalPhase`, `CAsyncDrain`, `CGpuSettle (SettleCta | SettleGrid)`, `CSysRelease`, `CSysAcquire`, `CRemoteCopy`, `CRemoteAdd`, `CRemoteWrite`, `CExit`.
  - `protocol_semantic_ok (P : cprog) : Prop` — 10 semantic obligations: `ps_fault_free`, `ps_drf_ra`, `ps_push_drf_ra`, `ps_mixed_push_pull_drf_ra`, `ps_cross_gpu_conflict_ordered`, `ps_deadlock_free`, `ps_terminates`, `ps_epoch_distinct`, `ps_settle_before_release`, `ps_exit_bracketed`.
- **Decidable Checker (`src/analyses/collective/MultiGpuProtocolChecker.v`):**
  - `mgpu_protocol_ok (P : cprog) : bool` with master soundness theorem `mgpu_protocol_ok_implies_semantic_ok`.
  - **12 executable negative controls** verifying rejection of `.gpu` scope, missing settle, unfenced async, ABA epoch reuse, missing exit bracket, cyclic deadlock, cross-GPU RW race, sync-after-async, wrong-channel settle, push peer-touch race, push WAW race, and `W >= 3` mixed push+pull race (`neg_w3_mixed_push_pull_race_rejected`).
- **6 Symbolic Collective Protocol Families (proved for arbitrary $W \ge 2$ / $W = 2^k$):**
  1. `TwoShotAllReduceProtocol.v` — Pull and 2-sync P2P push AllReduce.
  2. `TilePipelinedProtocol.v` — `GEMM + ReduceScatter` with per-tile `SettleCta` (zero grid barriers).
  3. `RingCollectiveProtocol.v` — Push Ring AllGather + 1-sync `W=2` variant.
  4. `TreeCollectiveProtocol.v` — $O(\log W)$ hypercube AllReduce for $W = 2^k$.
  5. `MoEAllToAllProtocol.v` — Variable-length prefix-sum disjoint `CRemoteWrite` dispatch/combine.
  6. `BoundedRingPipelineProtocol.v` — $O(S)$ bounded-ring backpressure + Tier-2↔Tier-3 `ByteMemory` bridge.
- **Sharded Pipeline IR (`src/spec/ir/ShardedPipelineProgram.v`):**
  - `buffer_distribution`: `DistReplicated | DistSharded | DistPartialSum | DistSymmetricScratch`.
  - `sharded_pipeline_ok : sharded_pipeline -> bool` validates both `CollectiveStage` distribution transitions and `LocalComputeStage` buffer bounds/non-scratch invariants.
  - `single_gpu_pipeline_embeds` embeds existing KCert single-GPU pipelines; `gemm_allreduce_rmsnorm_sharded_pipeline_ok` certifies the fused TP transformer block.
- **Numerical Error Composition (`CollectiveFloatBounds.v`, `CollectiveMultiPrecBounds.v`):**
  - `gemm_collective_error_compose` (FP32 GEMM + atomic/tree/linear collective).
  - Multi-precision envelopes: BF16, FP16 (`65504` overflow guard + FTZ), FP8 WGMMA + collective, Ring Attention online-softmax composition, and $D$-coordinate RMSNorm Lipschitz $(1 + \sqrt{D}) / \sqrt{\varepsilon_{\text{rms}}}$ (`gemm_allreduce_rmsnorm_vector_end_to_end`).

### 5.2 Extracted Native OCaml CLI (`outputs/public/multigpu_core`)

Built via `python3 src/extract/build_multigpu.py`. Every `compile` invocation runs the extracted Rocq `mgpu_protocol_ok` checker before printing MLIR:

```bash
./outputs/public/multigpu_core compile twoshot_allreduce <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile ring_allgather <W> <N> <blocks> <threads>
./outputs/public/multigpu_core compile tp_gemm_reducescatter <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_reducescatter_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_rs_tf32_bk32 <W> <M> <N> <K> <BM> <BN> <blocks>
./outputs/public/multigpu_core compile tp_allgather_gemm_tf32 <W> <M> <N> <K> <BM> <BN> <BK> <blocks>
./outputs/public/multigpu_core compile tp_gemm_allreduce_rmsnorm_tf32 <W> <M> <N> <K> <blocks>
./outputs/public/multigpu_core check-negatives
```

Output JSON schema:
```json
{
  "status": "certified",
  "protocol_verified": true,
  "check_and_emit_ms": 1.74,
  "entry_point": "kcert_twoshot_allreduce_f32",
  "binding": {
    "entry_point": "kcert_twoshot_allreduce_f32",
    "argument_abi": ["pointer", "pointer", "pointer", "pointer", "i32", "i32"],
    "grid_dim": [16, 1, 1],
    "block_dim": [256, 1, 1],
    "cooperative": true,
    "requires_coresidency": true,
    "dynamic_smem_bytes": 0,
    "target": {"architecture": "sm_80", "profile": "a100@v0"}
  },
  "mlir": "..."
}
```

### 5.3 Python Backend Receipt Builder & Multi-GPU Runtimes

1. **`runtime/backend/multigpu_build.py`:**
   - `invoke_multigpu_core(kernel, *args)` — runs `outputs/public/multigpu_core`.
   - `build_multigpu_emission(mlir_text, binding, out_dir, ...)` — executes `mlir-opt 22.1.8` → `externalize_dynamic_shared_memory` → `validate_ptx` (rejects `.ftz`/`.approx`) → `ptxas 12.3 (-arch=sm_80 -O3 --fmad=false)` → `audit_sass_collective_hygiene` (`cuobjdump` audit of `.SYS` syncs, `MEMBAR.GPU`, and `stack_bytes`) → signed `build.json` receipt.
   - `compile_certified_multigpu_kernel(kernel, *args, out_dir=...)` — end-to-end one-call wrapper.
2. **`runtime/launch/multigpu.py`:**
   - `MultiGpuLaunchContract` — enforces `P_M2` (symmetric extents, 128-byte alignment, disjointness, P2P access, per-device cooperative SM co-residency).
   - `SignalEpochManager` — monotonic anti-ABA epochs across launches without host resets; refuses `u32` wrap before overflow and runs a host-synced all-rank reset when needed.
   - `check_p2p_topology(...)`, `check_per_device_cooperative_capacity(...)`, `launch_multigpu_kernel(...)` (per-device `cuLaunchCooperativeKernel`, zero deprecated `cuLaunchCooperativeKernelMultiDevice`, CUDA context save/restore).
3. **`runtime/launch/multigpu_torch.py` (Single-Process UVA):**
   ```python
   with MultiGpuTorchContext(devices=[0, 1]) as ctx:
       prepared = ctx.prepare_kernel(receipt_path, payload_bytes=..., num_channels=...)
       prepared.launch_twoshot_allreduce(inputs, outputs)  # 0 host syncs between launches
   ```
   Also exports `CollectiveFloatBounds` helpers (`atomic_f32_bound`, `tree_f32_bound`, `gemm_collective_error_bound`).
4. **`runtime/launch/multigpu_ipc.py` (Multi-Process `torchrun` CUDA IPC):**
   ```python
   with MultiGpuIpcContext(process_group=pg) as ctx:
       buf = ctx.alloc_symmetric(shape=(M, N), dtype=torch.float32)  # cuMemAlloc_v2 + CUipcMemHandle
       prepared = ctx.prepare_kernel(receipt_path, payload_bytes=buf.nbytes, num_channels=...)
       prepared.launch(buf)  # zero-copy __cuda_array_interface__, GPU-synced teardown
   ```

---

## 6. Key Design Choices & Tradeoffs

1. **Coarse-only in Layer 0; fine multi-CTA model in Layer 1 (0 TCB):** Keeping `CollectiveSyncModel.v` at the sync-point abstraction minimizes Layer 0 TCB and leaves single-GPU `Capabilities.v` and `PipelineProgram.v` untouched, while `CollectiveFineValidation.v` proves the coarse rules are sound and tight.
2. **Profile-split `P_M1` (`ClauseGenericSys` vs. `ClauseTmaAsyncSys`):** Isolates Hopper async-proxy TMA obligations from Ampere generic NVLink obligations (proved orthogonal in `MultiGpuPremiseAudit.v`).
3. **First-class `CRemoteWrite` P2P push:** Enables 1-sync `W=2` Ring AllGather, 2-sync Two-Shot AllReduce, and MoE All-to-All while statically rejecting push WAW, push peer-touch, and `W >= 3` mixed push+pull races.
4. **Decoupling `requires_coresidency` from `cooperative`:** Tile-pipelined (`SettleCta`) kernels omit the grid barrier (`%kgrid_counter`, `cooperative=false`) yet still spin-wait on remote `.sys` flags. Separating `requires_coresidency=true` ensures SM co-residency checks and `cuLaunchCooperativeKernel` are always enforced without paying for unnecessary grid barriers.
5. **Anti-ABA `SignalEpochManager`:** Advances monotonic per-launch epoch strides (`launch_gen * max_ep_per_launch`) proved collision-free in `launch_gen_epoch_separation`, eliminating host-blocking `cudaDeviceSynchronize()` + `memset` resets between back-to-back launches.
6. **Dedicated `cuMemAlloc_v2` + `CUipcMemHandle` for `torchrun`:** Avoids PyTorch `CUDACachingAllocator` sub-allocation pool conflicts, giving exact symmetric IPC handles wrapped as zero-copy PyTorch tensors via `__cuda_array_interface__` with stream-synchronized teardown.
7. **`BK=32` XOR-swizzled SMEM + L2 rasterization + `MEMBAR.GPU = 0`:** Doubles MMA compute-to-`cp.async` ratio, eliminates SMEM bank conflicts, boosts L2 reuse, and uses per-tile `SettleCta` ownership to eliminate all grid-wide `MEMBAR.GPU` fences.

---

## 7. Independent Adversarial Review Resolution (`c0847e3`)

| ID | Issue Identified | Fix Applied |
|---|---|---|
| **C1** | `ci/floating_foundation_policy.json` `strict_audit_sha256` mismatch | Re-synced digest with `test/check_statement_assumptions.v` and re-locked core snapshot + protected manifest. |
| **C2** | `W >= 3` mixed push+pull data-race gap | Added `ps_mixed_push_pull_drf_ra`, `ps_cross_gpu_conflict_ordered`, and `neg_w3_mixed_push_pull_race_rejected`; re-proved all 6 protocol families. |
| **C3** | Circular Seam-3 hypothesis & 2-event `CRemoteAdd` lowering | Fixed 3-event `CRemoteAdd` lowering and genuinely derived `cross_gpu_payload_handoff_discipline` in `CollectiveScopedBridge.v`. |
| **M1** | Missing `P_M1`–`P_M4` rows in `docs/TRUST_BOUNDARY.md` | Added all Phase 5 hardware premise rows to `docs/TRUST_BOUNDARY.md`. |
| **M2** | Co-residency deadlock risk on `cooperative=false` spin-wait kernels | Decoupled `requires_coresidency` from `cooperative` across OCaml CLI, receipt builder, UVA runtime, and IPC runtime. |
| **M3 / Min #2,#5** | 4 dead SSA constants; undocumented TF32 finite-normal / emitter / RMSNorm preconditions | Removed dead constants; explicitly documented `a100_mma_tf32_operand_bits_conformance`, Layer 2 correspondence boundary, and `eps > 0`. |
| **M4** | CUDA IPC teardown stream race & asymmetric exception hang risk | Added `_sync_local_gpu` before unmap/barrier/free, closed-state guards, and `RuntimeWarning` on asymmetric exception skip. |
| **M5** | Section 4 fused TF32 kernels not wired into reproducible benchmark script | Integrated all 3 Section 4 kernels into `bench/parallelkernelbench/run_tp_bench.py` and regenerated live 2× A100 NV12 results. |
| **M6 / Min #1,#4,#6** | Export/build list gaps, context restore, cubin cache key, `LocalComputeStage` validation, stale plan doc | Fixed `__all__`, `dep_v`, `cuCtxGetCurrent` save/restore, `(mtime_ns, size)` cache key, `LocalComputeStage` bounds check, and plan doc. |

---

## 8. Benchmark Summary (Live 2× A100 80GB NV12)

From `bench/parallelkernelbench/REPORT.md` and `bench/parallelkernelbench/results_2xa100_nv12.json` (vs. PyTorch/cuBLAS TF32 + NCCL baseline):

| Kernel Family | Representative Shape | KCert Latency | Throughput / BusBW | Speedup vs. PyTorch+NCCL | SASS & Numerics |
|---|---|---|---|---|---|
| **Two-Shot AllReduce** (`ar_64KB / 1MB / 16MB`) | `16 MB` (`f32`) | `130.5 μs` (`26.8 μs` @ 1MB) | `128.5 GB/s` busbw | **`1.25×`** (**`1.99×`** @ 1MB) | `0` stack; within proved bound |
| **Push Ring AllGather** (`ag_64KB / 1MB / 16MB`) | `16 MB` (`f32`) | `68.5 μs` (`24.8 μs` @ 1MB) | `122.5 GB/s` busbw | **`1.57×`** (**`1.38×`** @ 1MB) | `0` stack; bit-exact |
| **Fused GEMM + ReduceScatter (`BK=32` TF32)** | `2048×4096×2048` / `×4096` | `461.2 μs` / `842.8 μs` | `74.51` / `81.54 TFLOPS` | **`1.11×`** / **`1.01×`** | `MEMBAR.GPU = 0`, `stack = 0`, `0.21–0.29%` of bound |
| **Fused AllGather + GEMM (TF32)** | `1024×2048×2048` / `2048×4096×4096` | `175.2 μs` / `836.9 μs` | `49.04` / `82.11 TFLOPS` | **`1.14×`** / **`1.04×`** | `MEMBAR.GPU = 0`, `stack = 0` |
| **Fused GEMM + AllReduce + RMSNorm (TF32)** | `512×2048×1024` / `2048×4096×4096` | `98.0 μs` / `1002.4 μs` | `68.55 TFLOPS` (`2048³`) | **`1.27×`** / **`1.02×`** | Bit-identical across ranks |

---

## 9. Roadmap: Phase 6 Follow-On Multi-GPU Work

1. **CI Policy & Main-Compiler Integration:** Register `P_M1`–`P_M4` in `ci/hardware_hypothesis_policy.json` and `test/check_floating_assumptions.v`; expose `neg_w3_mixed_push_pull_race_rejected` and `ShardedPipelineProgram` verification in `multigpu_core`; integrate into main `kcert_core`.
2. **Hopper (`sm_90a`) WGMMA+TMA, Multi-Precision (BF16/FP16/FP8), & NVSwitch `multimem` (`P_M3`):** Emit verified `sm_90a` WGMMA+TMA fused collective kernels, BF16/FP16/FP8 collective emitters backed by `CollectiveMultiPrecBounds.v`, and validate `P_M3` on multi-GPU NVSwitch hardware.
3. **Multi-Node RDMA / IBGDA (`P_M4`) & 4/8-GPU Scaling:** Build and validate live `P_M4` (`ProxyRdma` / NVSHMEM IBGDA) litmus tests and 4-GPU / 8-GPU Tree AllReduce, Ring AllGather, MoE All-to-All, and Ring Attention kernels across multi-node TACC Vista GH200 (`gh-dev` up to 8 nodes, `gh` up to 64 nodes) over 400Gb/s NDR InfiniBand.
4. **Formal Seam Tightening:** Mechanize emitter-to-protocol correspondence (MLIR/PTX instructions refining `cprog`), full end-to-end sharded functional value preservation, and verified/extracted host launch-contract checking.
5. **Production Runtime Integration:** Add CUDA Graphs capture/replay support (device-side epoch counter / multi-slot signal ring), `torch.library` custom ops, and NVSHMEM symmetric heap support.
