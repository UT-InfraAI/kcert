# Phase 4B: Scoped Acquire/Release Synchronization & DRF-RA Validation

Validation evidence for the standalone DRF-RA synchronization model in [ScopedAcquireRelease.v](../../../src/spec/machine/ScopedAcquireRelease.v) (derived theory in [ScopedAcquireReleaseTheory.v](../../../src/analyses/staged/ScopedAcquireReleaseTheory.v)) and the PTX scoped lowering contracts in [PtxScopedSync.v](../../../src/spec/target/PtxScopedSync.v) (derived theory in [PtxScopedSyncTheory.v](../../../src/analyses/staged/PtxScopedSyncTheory.v)).

The Rocq formalization models scoped relaxed flag operations (`OpRelaxedStore`/`OpRelaxedLoad`, lowered from `st.relaxed.<sc>.global.{u32,u64}` and `ld.relaxed.<sc>.global.{u32,u64}`), enforces PTX MCM moral strength on communicating flag operations in all fence synchronization rules (`SwFenceFence`, `SwFenceAcq`, `SwRelFence`), and explicitly proves non-vacuity (`fence_mp_nonvacuous_witness`, `ptx_scoped_sync_conformance_satisfiable`) and soundness counterexamples (`fence_plain_flag_no_sw_counterexample`, `scope_cta_cross_cta_counterexample`).

## Artifacts

- [a100_scoped_sync_litmus.cu](a100_scoped_sync_litmus.cu): Live A100 (`sm_80`) CUDA/PTX litmus harness covering `.gpu` direct/fence message passing, 4-CTA Stream-K chains, `.sys` direct/fence message passing, and two live hardware negative controls.
- [a100_scoped_sync_litmus.json](a100_scoped_sync_litmus.json): Scrubbed live A100 litmus results and `ptxas` scope-capability verification output.
- [gh200_scoped_sync_litmus.cu](gh200_scoped_sync_litmus.cu): Self-contained Hopper / GH200 (`sm_90a`) litmus harness covering `.cta`, `.cluster` (`__cluster_dims__(2, 1, 1)`), `.gpu`, and `.sys` scopes plus three negative controls.
- [gh200_scoped_sync_litmus.json](gh200_scoped_sync_litmus.json): Live GH200 (`sm_90a`) litmus results covering all four scopes and negative controls.

## Live A100 (`sm_80`) Results (`a100_scoped_sync_litmus.json`)

Hardware: NVIDIA A100 80GB PCIe (compute capability 8.0, 108 SMs, CUDA 13.0, `nvcc V13.0.88`).

| Test | PTX Instructions | Scale | Result |
| --- | --- | --- | --- |
| `mp_release_acquire_gpu_u32` | `st.release.gpu.global.u32` / `ld.acquire.gpu.global.u32` | 32 cross-SM pairs, 131,072 trials (1,048,576 payload words) | **0 stale reads (PASS)** |
| `mp_release_acquire_gpu_u64` | `st.release.gpu.global.u64` / `ld.acquire.gpu.global.u64` | 32 pairs, 131,072 trials (1,048,576 payload words) | **0 stale reads (PASS)** |
| `streamk_4cta_chain_fence_acq_rel_gpu` | `fence.acq_rel.gpu` + `st.relaxed.gpu` / `ld.relaxed.gpu` | 16 chains x 4 CTAs, 131,072 hops (1,048,448 payload words) | **0 stale reads (PASS)** |
| `mp_release_acquire_sys_u32` | `st.release.sys.global.u32` / `ld.acquire.sys.global.u32` | 32 pairs, 131,072 trials (1,048,576 payload words) | **0 stale reads (PASS)** |
| `mp_fence_acq_rel_sys_u32` | `fence.acq_rel.sys` + `st.relaxed.sys` / `ld.relaxed.sys` | 32 pairs, 131,072 trials (1,048,576 payload words) | **0 stale reads (PASS)** |
| `negative_control_relaxed_gpu_no_acq_rel` | `st.relaxed.gpu` / `ld.relaxed.gpu` (no release/acquire or fence) | 32 cross-SM pairs, 8,192 trials (65,536 payload words) | **65,456 stale reads (expected failure observed)** |
| `negative_control_cta_scope_cross_cta` | `st.release.cta` / `ld.acquire.cta` across distinct CTAs | 32 pairs (64 CTAs), bounded spin | **64/64 CTAs timed out (expected failure observed)** |

### Observed A100 (`sm_80`) SASS

- `.gpu` release/acquire emits `MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU` / `LDG.E.STRONG.GPU` + `CCTL.IVALL`.
- `.gpu` `fence.acq_rel.gpu` emits `MEMBAR.ALL.GPU` + `CCTL.IVALL`.
- `.sys` release/acquire and `fence.acq_rel.sys` emit `MEMBAR.ALL.SYS` + `STG.E.STRONG.SYS` / `LDG.E.STRONG.SYS` + `CCTL.IVALL`.
- Relaxed-only negative control omits both `MEMBAR` and `CCTL.IVALL`, leaving consumer SM L1 lines stale across SMs (65,456 / 65,536 words stale).
- `.cta` cross-CTA negative control emits only `MEMBAR.ALL.CTA` + `STG.E.STRONG.SM` / `LDG.E.STRONG.SM`, which never becomes visible across SMs (64 / 64 CTAs spin out).

## Live GH200 (`sm_90a`) Results (`gh200_scoped_sync_litmus.json`)

Hardware: NVIDIA GH200 120GB (compute capability 9.0, 132 SMs, CUDA driver 13040 / runtime 12050).

| Test | PTX Instructions | Scale | Result |
| --- | --- | --- | --- |
| `mp_release_acquire_cta_u32` | `st.release.cta.global.u32` / `ld.acquire.cta.global.u32` | 131,072 trials | **0 stale reads (PASS)** |
| `mp_fence_acq_rel_cta_u32` | `fence.acq_rel.cta` + `st.relaxed.cta` / `ld.relaxed.cta` | 131,072 trials | **0 stale reads (PASS)** |
| `mp_release_acquire_cluster_u32` | `st.release.cluster.global.u32` / `ld.acquire.cluster.global.u32` | 32 clusters (32 cross-SM), 131,072 trials | **0 stale reads (PASS)** |
| `mp_fence_acq_rel_cluster_u32` | `fence.acq_rel.cluster` + `st.relaxed.cluster` / `ld.relaxed.cluster` | 32 clusters, 131,072 trials | **0 stale reads (PASS)** |
| `mp_release_acquire_gpu_u32` | `st.release.gpu.global.u32` / `ld.acquire.gpu.global.u32` | 32 cross-SM pairs, 131,072 trials | **0 stale reads (PASS)** |
| `streamk_4cta_chain_fence_acq_rel_gpu` | `fence.acq_rel.gpu` + `st.relaxed.gpu` / `ld.relaxed.gpu` | 131,072 hops | **0 stale reads (PASS)** |
| `mp_release_acquire_sys_u32` | `st.release.sys.global.u32` / `ld.acquire.sys.global.u32` | 131,072 trials | **0 stale reads (PASS)** |
| `mp_fence_acq_rel_sys_u32` | `fence.acq_rel.sys` + `st.relaxed.sys` / `ld.relaxed.sys` | 131,072 trials | **0 stale reads (PASS)** |
| `negative_control_relaxed_gpu_no_acq_rel` | `st.relaxed.gpu` / `ld.relaxed.gpu` (no release/acquire or fence) | 32 cross-SM pairs | **65,529 stale reads (expected failure observed)** |
| `negative_control_cta_scope_cross_cta` | `st.release.cta` / `ld.acquire.cta` across distinct CTAs | 32 pairs (64 CTAs), bounded spin | **64/64 CTAs timed out (expected failure observed)** |
| `negative_control_cluster_scope_cross_cluster` | `st.release.cluster` / `ld.acquire.cluster` across distinct clusters | 32 cross-cluster pairs | **0 stale reads, 0 timeouts (`observed_hardware_failure: false`)** — see SASS note below |

### Honest SASS Note for `negative_control_cluster_scope_cross_cluster`

- The PTX Memory Consistency Model forbids relying on `.cluster`-scoped synchronization across distinct clusters (formalized by `scope_cluster_no_cross_cluster_sync` in `src/analyses/staged/ScopedAcquireReleaseTheory.v`).
- On GH200 (`sm_90a`), `ptxas -arch=sm_90a` conservatively lowers global-memory `.cluster` operations to `MEMBAR.ALL.GPU` + `STG.E.STRONG.GPU` / `LDG.E.STRONG.GPU` + `CCTL.IVALL`, which is strictly stronger than `.cluster` (sound under `scope_le_preserves_sw` / `scope_le_preserves_hb` because `ScopeCluster <= ScopeGpu`). Consequently, GH200 hardware does not exhibit a live failure on global-memory cross-cluster `.cluster` sync (`observed_hardware_failure: false`), even though the PTX ISA does not guarantee it across future architectures.

## Scope Capability & `sm_90a` Compile Verification

1. **`ptxas -arch=sm_80` rejects `.cluster` scope** (matching `ptx_scoped_cluster_requires_hopper` and `a100_rejects_cluster_scope` in `src/analyses/staged/PtxScopedSyncTheory.v`):
   - Tested `fence.acq_rel.cluster`, `st.release.cluster.global.u32`, and `ld.acquire.cluster.global.u32` with `ptxas -arch=sm_80 -O3`.
   - Exit code: `255` (`error : Feature '.cluster scope' requires .target sm_90 or higher`).
2. **GH200 litmus (`gh200_scoped_sync_litmus.cu`) compile-verified for `sm_90a`**:
   - `nvcc -arch=sm_90a -O3 -ptx gh200_scoped_sync_litmus.cu -o gh200_scoped_sync_litmus.ptx` -> exit code `0`, `0` errors, `0` warnings.
   - `ptxas -arch=sm_90a -O3 --fmad=false gh200_scoped_sync_litmus.ptx -o gh200_scoped_sync_litmus.cubin` -> exit code `0`, `0` errors, `0` warnings, `0` `(C7515)` warnings.
