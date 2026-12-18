# Extending KCert to Multi-GPU Collectives: Detailed Architecture & Verification Plan

**Status:** Phase 5 (PR #18, `feat/multigpu-collectives-design`) and Phase 6 (`feat/multigpu-phase6-hopper-multinode`: Hopper `sm_90a` WGMMA+TMA, BF16/FP16, Tree/MoE emitters, formal seam tightening, CUDA Graphs + `torch.ops.kcert_mgpu.*`, `ci/hardware_axioms.py` registration of `P_M1`–`P_M4`, and live 4× TACC Vista GH200 NDR InfiniBand NVSHMEM IBGDA `P_M4` validation) implemented and verified. See [MULTIGPU_ARCHITECTURE_REPORT.md](MULTIGPU_ARCHITECTURE_REPORT.md) and [phase6_vista_ibgda/README.md](../validation/phase6_vista_ibgda/README.md) for the complete architecture, API, and hardware benchmark writeup.  
**Target profiles:** `a100_nvlink@v0` (`sm_80`), `h100_nvlink@v0` (`sm_90a`, H100/H200/GH200), `gh200_ndr@v0` (`sm_90a` + 400Gb/s NDR InfiniBand / IBGDA)  
**Core invariant:** Zero custom axioms, zero `Admitted`, strict layer compliance (`ci/layers.json`), millisecond solver-free extracted OCaml checking (`outputs/public/multigpu_core`).

---

## 1. Executive Summary & Core Thesis

Extending KCert to multi-GPU collectives (NVLink P2P, CUDA Symmetric Memory / NVSHMEM-style kernels, Hopper/Blackwell NVSwitch `multimem` SHARP, and fused compute–communication kernels such as tile-pipelined `GEMM + ReduceScatter` and `AllGather + GEMM`) faces one primary verification hazard: **combinatorial proof blowup** if the semantics interleaves individual threads across `W` GPUs × `G` CTAs × `T` threads.

**Architectural thesis (3-Tier Sync-Point-Only Verification):**
We **do not** interleave individual threads across GPUs. Instead, we generalize the two proof-compression mechanisms KCert already relies on—*ownership-based confluence* (`OwnershipFrontier.v` + `OperationalConfluence.v` + `PhaseSchedule.v`) and *coarse epoch monitoring with local settlement* (`EpochStep.v` + `PtxEpochBridge.v`)—into a 3-tier hierarchy:

```text
Tier 3 — Cross-GPU Collective / Sync-Point Machine (NEW)
  • Interleaves ONLY collective synchronization points (cross-GPU barriers, per-channel/tile
    .sys release/acquire signals, reduction-epoch open/close, multimem collectives).
  • Actors are (gpu_rank, channel_or_tile), never individual threads.
  • Decidable static protocol checker verifies deadlock-freedom (via acyclic sync-DAG rank),
    cross-GPU DRF-RA (ScopeSys), monotonic epoch / ABA safety, collective exit bracketing,
    and algebraic collective value.

        ▲  Sync-Point Reduction Theorem + Named Hardware Conformance Premise
        │  Enforces 4 purely LOCAL (non-interleaved) obligations on each GPU phase:
        │    1. gpu_settled       (intra-GPU CTA/grid sync covers payload writes before .sys release)
        │    2. proxy_fenced      (per-CTA TMA commit_group + wait_group 0 + fence.proxy.async
        │                          before settlement & .sys release after async writes)
        │    3. footprint_sound   (phase accesses stay inside epoch-owned / shared-read byte slices)
        │    4. scope_is_sys      (every cross-GPU sync edge uses ScopeSys, never .cta/.cluster/.gpu)
        ▼

Tier 2 — Intra-GPU Phase Semantics (EXISTING KCert, unchanged)
  • Each local phase between collective sync points is an admitted single-GPU KCert stage.
  • Intra-GPU thread interleaving is already eliminated by OwnershipFrontier + PhaseSchedule
    (byte-level stages) or EpochStep + thread_phased (Hopper TMA/WGMMA composites).

Tier 1 — Per-Thread Local Rewrites (EXISTING KCert, unchanged)
  • Vectorization, unrolling, quantization decode, local scheduling: purely sequential.
```

### 1.1 Minimal-TCB Split & Implemented Phase 5 Deliverables

Following KCert's [TRUST_BOUNDARY.md](../TRUST_BOUNDARY.md) discipline (mirroring `PtxClusterDsmem.v`, `GridBarrier.v`, and `PtxEpochBridge.v`), **Layer 0 (`src/spec/`) holds ONLY the small coarse sync-point state machine, profile-split PTX premises, capability gates, and sharding IR extensions**—no fine-grained multi-CTA machine or static protocol checker lives in the TCB.

**Machine-checked and validated today** (**21 Rocq modules** totaling **483+ proved theorems/lemmas/corollaries**, zero `Admitted`, zero compiler warnings, zero custom axioms; all non-Flocq modules strictly `Closed under the global context` via `Print Assumptions` in `test/check_statement_assumptions.v`; `CollectiveFloatBounds.v` and `CollectiveMultiPrecBounds.v` strictly within KCert's 4 standard Reals/Flocq axioms; `ci/check_layers.py`, `ci/check_admitted.py`, `ci/check_public_hygiene.py`, and **48/48 `pytest` runtime/cooperative tests** PASS):

1. **Minimal Layer 0 Trusted Spec (`src/spec/` — 5 files):**
   - `src/spec/machine/CollectiveSyncModel.v`: symmetric addressing (`sym_addr`, `sym_addr_injective`), `ScopedAcquireRelease` cross-GPU scope soundness, the coarse sync-point machine (`coarse_state`/`coarse_step`/`cprog_step`) with framed atomic local phases (`CLocalPhase`), explicit `CAsyncDrain` (Hopper `commit_group` + `wait_group 0` + `fence.proxy.async`), `CGpuSettle (SettleCta | SettleGrid)`, NVLink P2P push (`CRemoteWrite`), and semantic protocol preconditions (`protocol_semantic_ok` including `ps_push_drf_ra`, `protocol_no_async`) with **zero mention of any static checker or fine-grained machine**.
   - `src/spec/target/PtxMultiGpuPremises.v`:
     - `P_M2` (`multigpu_launch_info` + `multigpu_signal_contract`, safety-only excluding co-residency) + premise-free `launch_gen_epoch_separation` (anti-ABA across back-to-back launches).
     - `P_M1` (`nvlink_sys_conformance_clause`), split cleanly by profile into **`a100_nvlink_sync_conformance`** (`ClauseGenericSys`) and **`h100_nvlink_sync_conformance`** (`ClauseGenericSys /\ ClauseTmaAsyncSys`). Gated strictly on semantic `protocol_semantic_ok P` + `multigpu_signal_contract L`, never assuming `cs_fault = false` in the conclusion.
   - `src/spec/target/PtxMultimemPremise.v`: isolated deferred Layer 0 premises **`P_M3`** (`multimem_nvls_conformance` with `f16` `65504` no-overflow guard, FTZ/underflow term, and `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1` gate) and **`P_M4`** (`ibgda_rdma_proxy_conformance` with distinct `ProxyRdma` + `IbgdaQuiet` ordering and negative separation theorem), kept in a separate file so non-NVLS and non-RDMA kernels never import them.
   - `src/spec/target/MultiGpuCapabilities.v`: multi-GPU target capability gates (`a100_nvlink@v0`, `h100_nvlink@v0`, `gh200_ndr@v0`) governing P2P NVLink, `.sys` atomics, NVSwitch `multimem`, and IBGDA RDMA selection.
   - `src/spec/ir/ShardedPipelineProgram.v`: sharding distribution metadata (`DistReplicated`, `DistSharded`, `DistPartialSum`, `DistSymmetricScratch`) and multi-rank collective stage composition over KCert's sequential reference pipeline.
2. **Layer 1 Production Protocol Checker & Symbolic Collective Families (`src/analyses/collective/` — 12 files, 0 TCB):**
   - **`MultiGpuProtocolChecker.v`:** Universal soundness for **any** protocol accepted by `mgpu_protocol_ok rank P = true` (P2P pull and `CRemoteWrite` push): `mgpu_protocol_fault_free`, `mgpu_protocol_drf_ra`, `mgpu_protocol_push_drf_ra`, `mgpu_protocol_deadlock_free`, constructive `mgpu_protocol_terminates`, and **`mgpu_protocol_ok_implies_semantic_ok`**. Includes **11 executable negative controls** (all proved rejected for arbitrary `rank`).
   - **6 Verified Collective Protocol Families:** `TwoShotAllReduceProtocol.v` (all `W >= 1` + A100 device refinement), `TilePipelinedProtocol.v` (all `W, T >= 1` + H100 device refinement), `RingCollectiveProtocol.v` (all `W >= 2` + `CRemoteWrite` push + A100 device refinement), **`TreeCollectiveProtocol.v`** (`W = 2^k` binary-tree & double-tree reductions), **`BoundedRingPipelineProtocol.v`** (bounded `S`-slot `t mod S` ring buffers with consumer-to-producer backpressure), and **`MoEAllToAllProtocol.v`** (dynamic prefix-sum disjointness for irregular MoE dispatch/combine).
   - **Premise Audit, Scoped Bridge & Fine Validation:** `MultiGpuPremiseAudit.v` (`_satisfiable`, `_rejected_free`, `_refutes`, `h100_tma_clause_orthogonal_refutes`), `CollectiveScopedBridge.v` (operational-to-axiomatic `ScopedAcquireRelease` trace lowering and global DRF-RA under single-writer-per-epoch handoff), and `CollectiveFineValidation.v` (relocated `fine_state` + 3 fine-grained necessity counterexamples).
   - **Multi-Precision Flocq Numerical Bounds:** `CollectiveFloatBounds.v` (FP32 tree/ring/atomic envelopes + Tier-2+Tier-3 GEMM+collective error composition) and **`CollectiveMultiPrecBounds.v`** (BF16/FP16 native & FP32-accumulated collective bounds, explicit `f16` `65504` no-overflow guards, FTZ vs. gradual underflow bounds, and Lipschitz RMSNorm composition).
3. **Layer 2–7 Certified Emitters, Extracted OCaml Compiler & Modern Multi-GPU Runtimes (`src/emit/`, `src/extract/`, `runtime/`):**
   - `src/emit/MultiGpuCollectivePrinter.v`, `src/emit/MultiGpuKernelEmitter.v`, and **`src/emit/MultiGpuFusedKernels.v`** (certified `BK=32` swizzled-SMEM `tp_gemm_rs_tf32_bk32`, overlapped `tp_allgather_gemm_tf32`, and single-kernel `tp_gemm_allreduce_rmsnorm_tf32` with strict IEEE `sqrt.rn.f32`/`div.rn.f32`).
   - `src/extract/MultiGpuExport.v` + `src/extract/build_multigpu.py` → native OCaml `outputs/public/multigpu_core` + `runtime/backend/multigpu_build.py` (signed `build.json` cubin receipts + `validate_ptx` + SASS hygiene audit).
   - Modern per-device cooperative & co-residency runtimes (zero deprecated multi-device API): `runtime/launch/multigpu.py` (`MultiGpuLaunchContract`, `SignalEpochManager`), `runtime/launch/multigpu_torch.py` (`MultiGpuTorchContext`, `PreparedMultiGpuLaunch`), and **`runtime/launch/multigpu_ipc.py`** (1-process-per-GPU CUDA IPC symmetric memory via `cuMemAlloc_v2` + `cuIpcGetMemHandle`/`cuIpcOpenMemHandle` + `torch.distributed` handle exchange).
4. **Live Hardware Evidence (2× A100 NV12 + GH200 `sm_90a`) & Reproducible ParallelKernelBench Suite:**
   - **2× A100 NV12 (`docs/validation/phase5_multigpu/`):** All 5 positive controls passed with 0 errors (`mp_sys_cross_gpu_u32` across 393,216 NV12 trials, 16-launch Two-Shot AllReduce, 64-tile pipelined `GEMM+RS` with `MEMBAR.ALL.GPU = 0`, cross-GPU `atom.add.sys.f32` with 4,091/4,096 bit-variant elements and 0 Higham violations); all 3 negative controls triggered live hardware failures (`.gpu` scope: 1,907 stale reads; missing `CGpuSettle`: 158,973 stale reads; missing exit bracket: 524,288/524,288 poisoned reads).
   - **GH200 `sm_90a` (`docs/validation/phase5_gh200/`):** 32,768 positive TMA GMEM store trials and 4,096 Grace-Hopper NVLink-C2C GPU→CPU rounds gave 0 stale reads; **honest negative-control finding:** all 5 TMA negative controls observed 0 stale reads on this single-GPU GH200 stepping despite SASS confirming `DEPBAR.LE`/`FENCE.VIEW.ASYNC.*` removal because `st.release.sys` lowers through `MEMBAR.ALL.SYS` (retaining `CAsyncDrain` as a mandatory PTX ISA obligation); single-GPU GH200 reported `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 0`; 2-node InfiniBand NDR NCCL collective baselines recorded.
   - **Benchmarks (`bench/parallelkernelbench/run_tp_bench.py` + `REPORT.md`):** Reproducible end-to-end compilation & live 2× A100 NV12 benchmark suite covering standalone Two-Shot AllReduce, Ring AllGather, `BK=16`/`BK=32` `TP GEMM + ReduceScatter`, `AllGather + GEMM`, and `GEMM + AllReduce + RMSNorm` vs. PyTorch TF32 + NCCL.

### 1.2 Honest Seam Analysis & Phase 5 Scope

Following our independent TCB & Architecture Review, we explicitly document the **three real seams** between existing single-GPU KCert modules and multi-GPU collectives—never overclaiming that single-GPU modules cover them out of the box:

1. **Seam 1 — Single-GPU `PhaseSchedule.v` / `GridBarrier.v` vs. mid-kernel `CGpuSettle`:** `PhaseSchedule.v` erases single-CTA schedules with no peer readers, and `GridBarrier.v` (`grid_barrier_conformance`) is a whole-launch (`init -> final`) theorem. Mid-kernel intra-GPU settlement (`SettleCta` = `bar.sync 0` for per-tile channels; `SettleGrid` = grid barrier for GPU-wide channels) ordering payload writes before `st.release.sys.global` is therefore explicitly part of `P_M1` (`ClauseGenericSys`) and validated by live hardware negative litmus tests (`neg_unsettled_cta_release`).
2. **Seam 2 — `PtxEpochBridge.v` covers SMEM slot reuse ONLY, NOT Hopper TMA GMEM store visibility:** `PtxEpochBridge.v` explicitly excludes global memory (`ActBulkCommit`/`ActBulkWait` track SMEM reuse, and `TmaBulkStore.v` only asserts completion at kernel exit). Therefore, per-CTA Hopper TMA GMEM store completion (`cp.async.bulk.commit_group` + `cp.async.bulk.wait_group 0` + `fence.proxy.async` before settlement & `st.release.sys`) is isolated in a **Hopper-only clause (`ClauseTmaAsyncSys`)** of `h100_nvlink_sync_conformance` (never imported by A100 profiles). Live GH200 validation (`docs/validation/phase5_gh200/README.md`) verified the positive path across 32,768 trials and documented honestly that all 5 negative controls gave 0 stale reads on single-GPU GH200 silicon due to `MEMBAR.ALL.SYS` over-synchronization.
3. **Seam 3 — Axiomatic `ScopedAcquireRelease.v` vs. Operational `coarse_state` (Partially closed in `CollectiveScopedBridge.v`; honest residual scope):** `CollectiveScopedBridge.v` lowers operational `coarse_steps` over disjoint payload/signal byte addresses into `ScopedAcquireRelease.scoped_event` traces (modeling each GPU `g` as representative agent `gpu_agent g 0 0`) and proves `protocol_semantic_ok_scoped_trace_drf_ra` (`scoped_causal_visibility`, global `drf_ra_race_free` under single-writer-per-epoch handoff, and exact peer value observation `v_r = v_w`), with a concrete 2-GPU non-vacuity witness (`two_gpu_witness_end_to_end`). **Honest residual gap:** `lower_coarse_trace` abstracts intra-GPU multi-CTA interleavings to one agent per GPU and assumes single-writer-per-epoch handoff; bridging multi-CTA instruction-level `PtxScopedSync.v` traces directly to `coarse_steps` remains discharged by `P_M1` (`a100_nvlink_sync_conformance` / `h100_nvlink_sync_conformance`) and checked empirically by the live litmus suite.

**Remaining follow-up work (post-PR #18):**
- Live Hopper/Blackwell NVSwitch SHARP (`CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED = 1`) FP/subnormal/overflow sweeps to empirically validate `P_M3` (`multimem_nvls_conformance`),
- Live multi-node GPUDirect Async / InfiniBand RDMA (`put_nbi` + `quiet` + `signal`) litmus validation for `P_M4` (`ibgda_rdma_proxy_conformance`),
- Integrating `src/forms/multigpu_*/` passes directly into KCert's unified `source_core` pass pipeline alongside standalone `multigpu_core`.

---

## 2. Reuse Inventory: What KCert Already Provides

| Multi-GPU Requirement | Existing KCert Module (on `main`) | How It Reuses / Extends |
|---|---|---|
| 4-level scope lattice (`ScopeCta`, `ScopeCluster`, `ScopeGpu`, `ScopeSys`) & `st_gpu : N` | `src/spec/machine/ScopedAcquireRelease.v` | Already has `st_gpu : N`, `ScopeSys`, `morally_strong`, `scoped_sw`, `scoped_hb`, `scoped_causal_visibility`. Directly reused for cross-GPU DRF-RA. |
| PTX `.sys` release/acquire/fence lowering contracts | `src/spec/target/PtxScopedSync.v` & `src/analyses/staged/PtxScopedSyncTheory.v` | Already emits/validates `st.release.sys.global.{u32,u64}`, `ld.acquire.sys.global.{u32,u64}`, `fence.acq_rel.sys`. Direct foundation for `P_M1` (note: GH200 ATS work on unmerged branch `feat/wire-redux-scalar-fp-indirect-gh200` is a parallel precedent, not a dependency). |
| Symmetric peer addressing + decidable collective protocol checker | `src/spec/target/PtxClusterDsmem.v` & `src/analyses/staged/ClusterDsmemProtocol.v` | Exact structural template: peer-rank flat addressing, split-barrier/exit-bracketing checker, symbolic Ring Exchange & `log2(N)` Tree Reduction. |
| Generation-bit atomic barrier & co-residency split | `src/spec/target/GridBarrier.v` & `src/spec/machine/GridRelease.v` | Exact zero-axiom counter arithmetic (`grid_generation`) and explicit separation of safety premise (P1) from runtime co-residency liveness (P2). |
| Non-deterministic concurrent reductions + Flocq Higham error envelope | `src/spec/machine/AtomicReduction.v`, `src/spec/target/PtxAtomics.v`, `src/analyses/numerics/AtomicFloatReduction.v` | Already includes `ScopeSys` atomics and order-independent IEEE-754 binary32 `atomic_f32_envelope`. Extend to BF16/FP16 & `multimem.ld_reduce` with explicit overflow/underflow guards. |
| Ownership confluence & phase-schedule erasure | `src/spec/machine/OwnershipFrontier.v`, `OperationalConfluence.v`, `PhaseSchedule.v` | Pattern for collapsing fine-grained intra-phase interleavings to one canonical phase order. |
| Coarse epoch monitor + local settlement & WAR proxy-fence bridge | `src/spec/machine/EpochStep.v`, `src/spec/target/PtxEpochBridge.v`, `PtxEpochSched.v` | Direct precedent for keeping PTX hardware bridging coarse-grained with local `thread_settled`/`thread_phased` + `fence.proxy.async` + `cp.async.bulk.wait_group` checks. |
| Multi-stage pipelines & Lipschitz error composition | `src/spec/ir/PipelineProgram.v`, `src/spec/numerics/Policy*.v` | Extend `PipelineProgram.v` with sharding annotations so `GEMM → AllReduce → RMSNorm` composes end-to-end error bounds. |

---

## 3. Reference Semantics & Sharding Contracts

### 3.1 Single-Image Sequential Reference + Sharding (`kcert.collective-contract/v1`)
To unify standalone collectives and fused compute–communication kernels under KCert's existing refinement theorem (`S' ⊑_Π S`), the **reference semantics** remains a deterministic sequential MLIR `@pipeline` over logical tensors, augmented with a **sharding contract**:

- **World & Rank parameters:** `world_size : nat` (`1 <= W <= W_max`, or concrete `W ∈ {2, 4, 8, 16}` for intra-node NVLink cliques), plus runtime rank `r < W`.
- **Buffer distribution annotations** (extending `buffer_requirement` in `src/spec/problem/InputContract.v`):
  - `DistReplicated`: every rank `r < W` holds an identical logical copy in `DeviceGlobalDomain r`.
  - `DistSharded (axis : nat) (shard_elems : Z)`: logical slice `[r * shard_elems, (r + 1) * shard_elems)` lives in `DeviceGlobalDomain r`.
  - `DistPartialSum`: each rank `r < W` holds a local partial tensor `X_r`, representing the logical sum `∑_{r < W} X_r`.
  - `DistSymmetricScratch (elem_bytes : Z)`: per-rank symmetric scratch & signal buffers (disjoint from all payload buffers on every rank, generalizing `grid_counter_separated` in `GridBarrier.v`).
- **Logical meaning of collectives in the sequential reference:**
  - `AllReduce(DistPartialSum → DistReplicated)`: sequential fold over `r = 0..W-1` written to every rank's output view.
  - `ReduceScatter(DistPartialSum → DistSharded)`: sequential fold over `r = 0..W-1` for shard `d`, written to rank `d`.
  - `AllGather(DistSharded → DistReplicated)`: pure index copy assembling shards `0..W-1` on every rank.
  - `AllToAll(DistSharded(d0) → DistSharded(d1))`: pure permutation / block transpose across ranks (or prefix-sum indexed scatter for MoE).
- **Why this matters:** A fused `GEMM + ReduceScatter` kernel refines a 2-stage sequential `@pipeline` (`@matmul` followed by `@reduce_scatter`). KCert's existing multi-stage refinement and Lipschitz error propagation apply directly across the compute→collective→epilogue boundary.

### 3.2 Collective Observation & Refinement Theorem
Generalizing `SourceGuarantee.v`:
- A **multi-GPU outcome** is the tuple of caller-visible global allocations across all ranks `r < W` (`forall r < W, byte_memory_equiv (rank_result r final) (expected r)`), ignoring per-rank scratch, signal flags, SMEM, and registers.
- **Exact refinement:** `∀ input ∈ C_collective, O_input(S') ⊆ O_input(S)` (covers `AllGather`, `Broadcast`, `AllToAll`, integer `AllReduce`/`ReduceScatter`, and canonical-order FP reductions).
- **Numerical refinement (`⊑_Π`):** every rank's output bytes lie within the declared Flocq/Lipschitz budget of the sequential reference outcome, with all non-output caller bytes framed bitwise identically.

---

## 4. Detailed Formal Design (3-Tier Architecture & Module Layout)

Every new file respects `ci/layers.json` (no upward imports) and keeps `src/spec/` minimal (protected path).

### 4.1 Layer 0: Trusted Specification (`src/spec/` — Minimal TCB)

1. **`src/spec/machine/CollectiveSyncModel.v`** *(prototyped in this worktree — 318 lines, coarse machine ONLY; zero fine-grained CTA machine in `src/spec/`)*
   - **Symmetric global addressing:** `sym_addr := (owner_gpu, offset)` with injectivity (Phase 5A migrates `nat` slots to `Z` byte offsets aligned with `ByteMemory.v`).
   - **Coarse sync-point-only machine (`coarse_state`, `coarse_step`, `cprog_step`, `cprog_steps`)**:
     - Models `CLocalPhase` (framed atomic local stage reading ONLY GPU `g`'s `reads` and writing ONLY GPU `g`'s `writes`), `CAsyncDrain` (Hopper `commit_group` + `wait_group 0` + `fence.proxy.async`), `CGpuSettle (SettleCta | SettleGrid) ch ep`, `CSysRelease`, `CSysAcquire`, `CRemoteCopy`, `CRemoteAdd`, `CExit`.
     - **Semantic protocol obligations (`protocol_semantic_ok`, `protocol_no_async`):** Zero mention of `mgpu_protocol_ok` or `rank`.
     - **Phase 5A extensions:** Add `CRemoteWrite peer dst_off val` (P2P push model with dual DRF-RA backpressure obligations) and `CoarseReductionEpoch` (atomic / `multimem` reduction epochs).

2. **`src/spec/target/Capabilities.v`** *(minimal extension)*
   - Add target selection gates (all `false` in `no_target_capabilities`):
     - `capability_p2p_nvlink : bool`
     - `capability_sys_atomics : bool`
     - `capability_multimem_nvls : bool`
     - `capability_max_nvlink_clique : nat` (e.g., `8` for 8×H100/A100 NVSwitch)

3. **`src/spec/target/PtxMultiGpuPremises.v`** *(prototyped in this worktree — 130 lines, zero axioms, all premises are `Prop` parameters)*
   - **`P_M2` (`multigpu_launch_info` + `multigpu_signal_contract`):** Safety-only runtime launch & cross-launch signal-buffer lifetime contract (alignment, signal/payload disjointness, `CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED`, and either host-synced zero-init or monotonic `ml_launch_gen` epoch shifting, backed by premise-free `launch_gen_epoch_separation`). Co-residency across `W` GPUs is excluded from safety and enforced by `runtime/launch/multigpu.py`.
   - **`P_M1` (`nvlink_sys_conformance_clause`, split into `a100_nvlink_sync_conformance` and `h100_nvlink_sync_conformance`):**
     - `ClauseGenericSys` (`a100_nvlink_sync_conformance`): generic-proxy `st.release.sys.global` / `ld.acquire.sys.global` + intra-GPU settlement (`SettleCta`/`SettleGrid`). Applies only to `protocol_no_async P`.
     - `ClauseTmaAsyncSys` (added by `h100_nvlink_sync_conformance`): Hopper per-CTA TMA GMEM store completion (`cp.async.bulk.commit_group` + `cp.async.bulk.wait_group 0` + `fence.proxy.async`) before settlement & `.sys` release.
     - Gated strictly on semantic `protocol_semantic_ok P` + `multigpu_signal_contract L`, never on an opaque checker and never assuming `cs_fault = false` in the conclusion.
   - **`P_M3` (`src/spec/target/PtxMultimemPremise.v`, separate file post-NVSwitch litmus):** Deferred until live NVSwitch SHARP probes measure exact FP/subnormal/overflow behavior (`f16` `65504` guard + `+(W-1)·η_fmt` FTZ term), kept in its own file so non-NVLS kernels never import it.
   - **`P_M4` (`ibgda_rdma_proxy_conformance`, Phase 5D):** Inter-node GPUDirect Async (`put_nbi` + `signal` + `quiet`).

4. **`src/spec/ir/PipelineProgram.v` & `src/spec/problem/InputContract.v`** *(Phase 5C)*
   - Add `buffer_distribution` metadata to `pipeline_buffer` / `buffer_requirement` and `CollectiveStageCall` for multi-rank stages while keeping existing single-GPU `kcert.program/v1` schemas 100% backwards-compatible.

---

### 4.2 Layer 1: Analyses, Protocol Checkers & Zero-TCB Validation (`src/analyses/collective/`)

1. **`CollectiveFineValidation.v`** *(prototyped in this worktree — 0 TCB cost)*
   - Hosts the relocated abstract `W × B` fine-grained multi-CTA machine (`fine_state`), `fine_to_coarse_sync_reduction` (per-`(gpu, cta)` async queues + per-CTA `FineAsyncDrain`), and 3 necessity counterexamples (`unsettled_release_stale_counterexample`, `unfenced_async_write_stale_counterexample`, `missing_exit_bracket_fault_counterexample`) as a zero-TCB internal consistency check.
   - **Phase 5A Seam-3 closure (`CollectiveScopedBridge.v`):** Prove `scoped_trace_refines_coarse` directly connecting `ScopedAcquireRelease.scoped_causal_visibility` + `PtxScopedSync.ptx_scoped_sync_conformance` to `cprog_steps` over `ByteMemory`, eliminating the axiomatic-vs-operational leap from the TCB.

2. **`MultiGpuProtocolChecker.v`** *(prototyped in `CollectiveSyncPrototype.v`)*
   - Decidable boolean checker `mgpu_protocol_ok rank P : bool` validating:
     1. Valid world size `W >= 1`, channel count `C >= 1`, and peer bounds `peer < W` (and `peer_accessible topo r peer`).
     2. Every cross-GPU sync op uses `ScopeSys` (`scope_is_sys`).
     3. Per-channel local settlement (`CGpuSettle ch ep` sets `gcs_settled_ch ch`) and proxy-clean state (`negb gcs_dirty_async`) precede every `CSysRelease`, synchronous `CWriteLocal`, `CRemoteCopy`, `CRemoteAdd`, `CRemoteWrite`, and `CExit`.
     4. Monotonic epoch discipline (`gcs_ep ch < ep` strictly increasing per `(rank, channel)` — prevents ABA).
     5. **Acyclic sync-DAG rank witness (`rank : gpu -> ch -> ep -> nat`):** Every `CSysRelease g ch ep` requires `gcs_rank <= rank g ch ep`, and every `CSysAcquire peer ch ep` raises `gcs_rank := max(gcs_rank, S (rank peer ch ep))` while verifying a matching release on `peer` with `rank peer ch ep' <= rank peer ch ep`. This eliminates all wait-for cycles statically.
     6. **Cross-GPU DRF-RA (`peer_writes_ordered_before`):** Every remote read of `(peer, off)` checks that every write to `off` on `peer` is followed by a `.sys` release already acquired by the reader (and for `CRemoteWrite`, checks symmetric backpressure acquire).
     7. **Collective Exit Bracketing:** Every remote access to `peer` checks that `peer` acquires a subsequent `.sys` release from the reader before `peer` executes `CExit`.
   - **General soundness theorems (all 4 proved today in prototype):** `mgpu_protocol_fault_free`, `mgpu_protocol_drf_ra`, `mgpu_protocol_deadlock_free`, and constructive `mgpu_protocol_terminates`.
   - **Production complexity & ring-buffered templates (Phase 5B):**
     - Replace prototype functional closure updates (`nat_upd1`/`nat_upd2`) with precomputed per-peer release/write summary maps (`O(W · L)` single pass, zero nested re-scans of `mp_prog P peer`).
     - For tile-pipelined schedules with `T` tiles and bounded **`S`-slot ring buffers** (`slot := t mod S`), add explicit consumer-to-producer backpressure (`CSysAcquire owner(t - S) (backpress_ch (t mod S)) (t / S)` before overwriting slot `t mod S`) and validate a **symbolic tile template** once for arbitrary `t1 ≠ t2` in `O(W)` time independent of `T`!

3. **Verified Protocol Family Instantiations (`src/analyses/collective/`)**:
   - `OneShotAllReduceProtocol.v`: 1-round all-to-all `.sys` pull + local sum (low-latency small tensors).
   - `TwoShotAllReduceProtocol.v` *(prototyped for all `W >= 1`)*: Phase 1 ReduceScatter (`r` reduces chunk `r`) → Phase 2 AllGather (`r` pulls chunk `c ≠ r` from peer `c`, keeping `(r, W+r)` strictly read-only after ep 2) → Exit bracket.
   - `RingCollectiveProtocol.v`: Direct generalization of `ClusterDsmemProtocol.ring_exchange_protocol` with `S`-slot ring-buffered pipeline (`slot := t mod S`) + backpressure signal (`t - S`) preventing fast-rank overwrites, supporting both pull (`CRemoteCopy`) and push (`CRemoteWrite`).
   - `TreeCollectiveProtocol.v`: Direct generalization of `ClusterDsmemProtocol.cluster_reduction_protocol` for `W = 2^k` (and double-binary-tree for bandwidth saturation).
   - `MultimemNvlsProtocol.v`: `bar_sys` → `multimem.ld_reduce` → local epilogue → `multimem.st` → `bar_sys`.
   - `TilePipelinedOverlapProtocol.v` *(prototyped for all `W, T >= 1`; Phase 5C upgrades to bounded `S`-slot ring buffer `t mod S` + backpressure)*: Per-tile `.sys` release/acquire flags `(r, t)` enabling concurrent GEMM production of tile `t+1` on GPU `r` while peer `owner(t)` reduces tile `t`, with zero whole-GPU barriers between tiles.
   - `MoEAllToAllProtocol.v` *(Phase 5D)*: Uses `IndirectAccess.v` + monotonic prefix-sum offset contract + `CRemoteWrite` push to prove destination slices `[off[r, d], off[r, d] + len[r, d])` are pairwise disjoint across source ranks `r`.

4. **Numerical Collective Bounds (`src/analyses/numerics/CollectiveFloatBounds.v`)**:
   - Deterministic canonical order: `γ_{W-1} · S + (W - 1) · η` (ring/linear) and `γ_{⌈log₂ W⌉} · S + ⌈log₂ W⌉ · η` (binary tree) via Flocq, with explicit no-overflow guard `S · (1 + γ_{W-1}) <= fmax(fmt)`.
   - Non-deterministic concurrent reductions (`atom.add.sys.f32`, `multimem.ld_reduce`): reuse `AtomicFloatReduction.atomic_f32_envelope` and add `BF16` (`prec = 8, emax = 128`) and `FP16` (`prec = 11, emax = 16`, explicit overflow guard against `65504`) envelopes (both FP32-accumulated and native half-precision), tracking gradual underflow vs. FTZ (`η_fmt`).
   - Lipschitz bridge lemmas composing `ε_gemm` + `ε_collective` + `L_norm` for fused `GEMM → AllReduce → RMSNorm`.

---

### 4.3 Layer 2–8: Emitters, Passes, Extraction & Python Runtime

- **Emitters (`src/emit/MultiGpuCollectivePrinter.v`):**
  - Emits normalized MLIR + inline PTX for:
    - Peer pointer indexing (`peer_ptrs[peer] + off`) with 128-bit vectorized loads/stores (`ld.global.v4.u32` / `st.global.v4.u32`).
    - `.sys` signal release/acquire (`st.release.sys.global.u32`, `ld.acquire.sys.global.u32`, `fence.acq_rel.sys`).
    - Hopper TMA GMEM store completion (`cp.async.bulk.commit_group` + `cp.async.bulk.wait_group 0` + `fence.proxy.async`) per issuing CTA before settlement.
    - Intra-GPU settlement (`bar.sync 0` for per-CTA channels, or `GridBarrierPrinter` sense-reversal counter for whole-GPU settlement).
    - Hopper NVLS (`multimem.ld_reduce.relaxed.sys.global.add.v4.f32`, `multimem.st.relaxed.sys.global.v4.f32`, `multimem.red.release.sys.global.add.u32`).
- **Verified Passes (`src/forms/multigpu_*/`):**
  - `collective.lower_allreduce` (parameters `θ = (protocol, channels, chunk_bytes, vec_width)`)
  - `collective.lower_allgather`, `collective.lower_reducescatter`, `collective.lower_alltoall`
  - `collective.fuse_gemm_reducescatter` (tile-pipelined producer→comm overlap)
  - `collective.fuse_allgather_gemm` (consumer-pipelined comm→GEMM overlap)
  - `collective.fuse_allreduce_norm` (persistent `GEMM + AllReduce + RMSNorm`)
  - All existing 96 single-GPU passes compose unchanged inside each rank's local phase via owned stages.
- **Extracted Checker Complexity (`src/extract/`):**
  - With precomputed per-peer write/release tables (Phase 5B), `mgpu_protocol_ok` runs in `O(W · L)` time (sub-millisecond in OCaml for `W ≤ 16`), completely independent of tensor size `N`, grid size `G`, and block size `T`.
  - For symbolic tile-pipelined schedules (`T` tiles, `S` ring buffer slots), the checker validates a **symbolic tile template** once for arbitrary `t1 ≠ t2`, remaining `O(W)` regardless of `T`.
- **Runtime Launch (`runtime/launch/multigpu.py`):**
  - Allocates symmetric buffers via CUDA Virtual Memory Management (`cuMemCreate` + `cuMemExportToShareableHandle` / `cuMemMap`) or CUDA Symmetric Memory / IPC handles, plus `cuMulticastCreate` + `cuMulticastBindMem` when `capability_multimem_nvls` is selected.
  - Performs `O(W)` launch-time contract checks:
    - `cuDeviceGetP2PAttribute` checking `CU_DEVICE_P2P_ATTRIBUTE_ACCESS_SUPPORTED` (for P2P loads/stores) and `CU_DEVICE_P2P_ATTRIBUTE_NATIVE_ATOMIC_SUPPORTED` (when `capability_sys_atomics` is used).
    - `cuDeviceGetAttribute` checking `CU_DEVICE_ATTRIBUTE_MULTICAST_SUPPORTED` (when `capability_multimem_nvls` is selected).
    - Identical extents & alignment across all `W` ranks, disjoint signal buffers satisfying the cross-launch lifetime contract (monotonic `launch_gen` or synchronized zero-init).
    - **Multi-device co-residency launch (modern CUDA):** Do **not** use deprecated/removed `cuLaunchCooperativeKernelMultiDevice`. Launch per-device cooperative kernels via `cudaLaunchKernelEx` + `cudaLaunchAttributeCooperative` (or `cuLaunchCooperativeKernel` per device stream) coordinated with host/stream launch barriers and active-SM occupancy budget checks (`cuOccupancyMaxActiveBlocksPerMultiprocessor`) so all `W` ranks are guaranteed co-resident without cross-device grid deadlock.

---

## 5. Hardware Litmus Validation Plan (`docs/validation/phase5_multigpu/`)

Following KCert's strict empirical validation standard (every premise has positive controls + live hardware negative controls, recorded in JSON with exact SASS inspection):

| Litmus Test | What It Validates | Expected Live Hardware Behavior |
|---|---|---|
| `mp_sys_cross_gpu_u32` / `u64` | `st.release.sys.global` / `ld.acquire.sys.global` over NVLink P2P (`P_M1`) | `0` stale reads across ≥ 1M trials |
| **`neg_gpu_scope_cross_gpu`** | Using `.gpu` instead of `.sys` across 2 NVLink GPUs | Stale reads or spin timeout observed (proves `.sys` is required!) |
| **`neg_unsettled_cta_release`** | CTA 0 issues `st.release.sys` without settling CTA 1's payload writes | Torn/stale reads observed on peer GPU (matches Rocq counterexample!) |
| **`neg_missing_proxy_fence_nvlink`** | Hopper TMA store to local GMEM + `st.release.sys` without `fence.proxy.async` | Stale reads observed on peer GPU |
| **`neg_missing_tma_wait_group_nvlink`** | Hopper TMA store + `fence.proxy.async` + `st.release.sys` **without** `cp.async.bulk.wait_group 0` | Stale/torn reads observed on peer GPU (proves `wait_group 0` is also required!) |
| `twoshot_allreduce_2_4_8gpu` | End-to-end Two-Shot NVLink AllReduce + exit bracketing + back-to-back launches (`P_M2`) | `0` mismatches, `0` compute-sanitizer errors |
| **`neg_missing_exit_bracket`** | Rank 0 overwrites symmetric buffer immediately after local reads without final barrier | Peer GPU observes corrupted payload |
| `multimem_ld_reduce_numerics` | NVSwitch SHARP `multimem.ld_reduce` on `f32`, `bf16`, `f16`, `s32` including subnormals, overflow boundaries (`65504` for `f16`), ties, ±0, ±∞, NaNs (`P_M3`) | Measures exact empirical rounding envelope & FTZ/subnormal behavior before locking `P_M3` |
| `atom_add_sys_cross_gpu_f32` | Cross-GPU `atom.add.sys.global.f32` vs. `AtomicFloatReduction.atomic_f32_envelope` | `0` envelope violations |

---

## 6. Phased Execution Milestones & CI Gates

| Phase | Scope | Exit Criteria |
|---|---|---|
| **5A — Foundation & Litmus** | `CollectiveSyncModel.v` (`CoarsePhase`, `CRemoteWrite`, `fprog_step`, `Z` offsets), `PtxMultiGpuPremises.v`, `Capabilities.v` gates, `CollectiveReductionTheory.v` (Lipton lowering bridge), `docs/validation/phase5_multigpu/` litmus suite | `make check` green, `0` `Admitted`, `0` custom axioms, live 2–8 GPU NVLink litmus JSON + negative controls recorded, `ci/hardware_axioms.py` updated. |
| **5B — Standalone Verified Collectives** | `MultiGpuProtocolChecker.v` (`O(W · L)` tables + `O(W)` symbolic ring templates), One-Shot / Two-Shot / Ring (`S`-slot backpressure) / Tree / NVLS protocols, `CollectiveFloatBounds.v`, `MultiGpuCollectivePrinter.v`, `runtime/launch/multigpu.py`, extracted `source_core` passes | End-to-end verified AllReduce / ReduceScatter / AllGather running natively on multi-GPU node, differential tested against NCCL/reference with `0` mismatches and millisecond checker latency. |
| **5C — Fused Compute–Comm Pipelines** | Sharding extensions in `PipelineProgram.v` & `InputContract.v`, `TilePipelinedOverlapProtocol.v` (`t mod S` bounded ring buffers), `collective.fuse_gemm_reducescatter`, `collective.fuse_allgather_gemm`, `collective.fuse_allreduce_norm` | End-to-end certified `WGMMA GEMM + ReduceScatter` and `GEMM + AllReduce + RMSNorm` with combined Flocq + Lipschitz bounds and measured latency speedup over unfused GEMM + NCCL. |
| **5D — Irregular & Scale-Out** | `MoEAllToAllProtocol.v` (dynamic prefix-sum disjointness + `CRemoteWrite`), `P_M4` IBGDA/RDMA async put+signal+quiet proxy model | Verified MoE token Dispatch/Combine and multi-node async collective protocol checker. |

---

## 7. Risk Register & Mitigations

1. **Protected-path churn (`src/spec/`):** Keep all derived proofs, checkers, and protocol instances in `src/analyses/collective/` (Rank 1) so `src/spec/` holds only minimal datatypes and hardware premise definitions (same split as `PtxClusterDsmem.v` vs. `ClusterDsmemTheory.v` / `ClusterDsmemProtocol.v`).
2. **Multi-GPU co-residency deadlocks:** Explicitly follow `GridBarrier.v`—prove deadlock-freedom *given* co-residency in the model, and enforce co-residency via per-device cooperative launches (`cudaLaunchKernelEx` + `cudaLaunchAttributeCooperative`) + active-SM occupancy checks in `runtime/launch/multigpu.py`.
3. **NVSwitch `multimem` undocumented FP behavior:** Never hardcode an assumed rounding order before hardware probing; run `multimem_ld_reduce_numerics` sweeps first (exactly as KCert did for A100 `div.approx` and Hopper TF32/FP8 MMA) and state the empirically validated envelope (including overflow & FTZ/underflow bounds) as a conditional premise `P_M3`.
4. **Checker latency scaling with tile count `T`:** Never unroll `T` tiles in the extracted checker; validate a symbolic per-tile ring-buffered protocol template (`slot := t mod S` with backpressure, proving injectivity of `(rank, tile) -> flag_id` and byte-slice disjointness symbolically for arbitrary `t1 ≠ t2`).

---

## 8. Independent Adversarial Review Resolution Log

An independent formal-verification review audited v1 of this plan and prototype, confirming that the 3-tier sync-point-only architecture is sound and well-aligned with KCert while surfacing concrete gaps. Every finding is tracked below:

| ID | Reviewer Finding | Resolution Status |
|---|---|---|
| **C1** | v1 checker did not reject cyclic acquire/release deadlocks (`GPU 0` waits on `GPU 1` while `GPU 1` waits on `GPU 0`), and had no universal deadlock-freedom theorem. | **Fixed & proved in prototype:** Added static sync-DAG `rank` check to `mgpu_protocol_ok`, proved universal `mgpu_protocol_deadlock_free` & constructive `mgpu_protocol_terminates`, and added `neg_cyclic_deadlock_rejected`. |
| **C2.3** | v1 checker allowed a synchronous `CWriteLocal _ _ false` after an unfenced async write before `CProxyFence`. | **Fixed & proved in prototype:** `check_gpu_ops` now requires `negb (gcs_dirty_async st)` on sync `CWriteLocal`, with `neg_sync_write_after_unfenced_async_rejected`. |
| **C3** | v1 checker did not check cross-GPU DRF-RA (remote reads before acquiring peer's release) and had no general DRF-RA theorem. | **Fixed & proved in prototype:** Added static `gcs_acq` tracking + `peer_writes_ordered_before` to `check_gpu_ops`, proved universal `mgpu_protocol_drf_ra`, updated Two-Shot `ts_phase2` to skip redundant self-copy, and added `neg_cross_gpu_rw_race_rejected`. |
| **C4** | v1 `nvlink_sync_point_conformance` lived in `src/spec/machine/` and was trivially satisfiable by a vacuous `tr = []` trace. | **Fixed & proved in prototype:** Moved to `src/spec/target/PtxMultiGpuPremises.v`, strengthened to require `admitted P = true`, `cprog_steps` to `protocol_done`, and `cs_fault = false`, and proved both `_satisfiable` and `_refutes`. |
| **M1.1** | v1 modeled `fs_pending_async` and `FineProxyFence` at GPU granularity rather than per-CTA. | **Fixed & proved in prototype:** Upgraded `fs_pending_async` to per-`(gpu, cta)` (`nat -> nat -> list (nat * nat)`), `FineProxyFence (g b : nat)` to per-CTA, and re-proved `fine_to_coarse_sync_reduction` with intra-GPU CTA offset disjointness. |
| **M1.5** | v1 tracked only a single boolean `gcs_settled` instead of per-channel settlement. | **Fixed & proved in prototype:** Upgraded to `gcs_settled_ch : nat -> bool` and added `neg_wrong_channel_settle_rejected`. |
| **m1 / m3** | Dead definitions in `CollectiveSyncModel.v`; missing negative controls. | **Fixed in prototype:** Deleted dead defs; expanded negative controls from 5 to 9 (all proved for arbitrary `rank`). |
| **C2.1 / C2.2 / C5** | Prototype `fine_to_coarse_sync_reduction` takes `fine_steps_proxy_disciplined` as a trace hypothesis and `coarse_step` still steps individual ops rather than macro-phases. | **Explicitly scoped to Phase 5A (§1.1, §4.1–4.2):** Add `CoarsePhase` + `fprog_step` lowering + Lipton mover proof discharging `fine_steps_proxy_disciplined` and `gpu_settled`. |
| **M1.2–M1.4 / M1.6** | Hopper TMA GMEM store also needs `commit_group` + `wait_group 0`; need `CRemoteWrite` push; cross-launch signal lifetime; `cuLaunchCooperativeKernelMultiDevice` is deprecated/removed. | **Fixed in plan (§4.1, §4.3, §5):** Added TMA `wait_group 0` + litmus test, `CRemoteWrite`, cross-launch signal lifetime contract, modern `cudaLaunchKernelEx` + `cudaLaunchAttributeCooperative`, and P2P/multicast attribute checks. |
| **M2 / M3 / m2** | Checker complexity (`nat_upd` closures & `T`-unrolling), `Z` offsets, `f16` overflow + FTZ underflow terms in `P_M3`, unmerged `MmaFp64AndAts.v` ref. | **Fixed in plan (§1.1, §2, §4.1–4.3):** Specified `O(W · L)` tables, `O(W)` symbolic `S`-slot ring templates (`t mod S` + backpressure), `Z` byte offsets, overflow + `+(W-1)·η` guards in `P_M3`, and grounded `P_M1` directly on `main`'s `PtxScopedSync.v` + `ScopedAcquireRelease.v`. |

### Round 2 — Independent TCB & Architecture Review

A second independent reviewer audited the minimal-TCB split against `docs/TRUST_BOUNDARY.md`, `PtxClusterDsmem.v`, `GridBarrier.v`, `PtxEpochBridge.v`, and `ScopedAcquireRelease.v`:

| Finding | Resolution Status |
|---|---|
| Moving `fine_state` out of `src/spec/` into Layer 1 (`CollectiveFineValidation.v`) improves TCB accuracy without weakening any guarantee. | **Implemented:** `CollectiveSyncModel.v` now contains only the coarse sync-point machine; `fine_state` + 3 counterexamples live in `src/analyses/collective/CollectiveFineValidation.v` (0 TCB). |
| `PtxEpochBridge.v` covers SMEM slot reuse ONLY—NOT Hopper TMA GMEM store visibility! Do not claim `PtxEpochBridge.v` discharges Hopper TMA GMEM ordering. | **Fixed in spec & plan (§1.2, §4.1):** Split `P_M1` into `ClauseGenericSys` (`a100_nvlink_sync_conformance`) vs. Hopper-only `ClauseTmaAsyncSys` (`h100_nvlink_sync_conformance`), and proved orthogonality (`h100_tma_clause_orthogonal_refutes`). |
| `PtxMultiGpuPremises.v` must NOT take an opaque `admitted : mgpu_protocol -> bool` or assume `cs_fault = false` in its conclusion. | **Fixed & proved:** Replaced with semantic `protocol_semantic_ok P` + `multigpu_signal_contract L` preconditions, removed `cs_fault = false` from conclusion, proved `mgpu_protocol_ok_implies_semantic_ok`, `launch_gen_epoch_separation`, non-tautological `nvlink_sys_conformance_satisfiable` (via `canonical_device`), and `nvlink_sys_conformance_rejected_free`. |
| Replace individual `CWriteLocal` steps with framed `CLocalPhase`, rename `CProxyFence` → `CAsyncDrain`, and tag `CGpuSettle` with `SettleCta | SettleGrid`. | **Implemented & proved:** Two-Shot `ts_phase0` collapses `W` stores into 1 `CLocalPhase`; `pipelined_gemm_rs` reads local input memory via `CLocalPhase` + `CAsyncDrain` + `CGpuSettle SettleCta`; proved end-to-end `twoshot_a100_device_refines_allreduce` and `pipelined_gemm_rs_h100_device_refines_spec`. |
| Seam 3 (`ScopedAcquireRelease.v` axiomatic traces vs. operational `coarse_state`) must be stated honestly and closed in Phase 5A. | **Documented (§1.2, §4.2):** Phase 5A proves `scoped_trace_refines_coarse` over `ByteMemory` to eliminate the axiomatic-vs-operational seam from the TCB. |
