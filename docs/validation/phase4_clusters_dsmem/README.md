# Phase 4A: General Hopper Thread-Block Clusters (1..16 CTAs) & Cross-CTA DSMEM

This directory documents the Rocq formalization, protocol verification, and GH200 (`sm_90a`)
CUDA/PTX litmus suite for **Phase 4A** (general Hopper thread-block clusters of `1, 2, 4, 8, 16`
CTAs and cross-CTA Distributed Shared Memory).

## Formal Specification & Proofs

### 1. Target Spec & Derived Theory: `src/spec/target/PtxClusterDsmem.v` & `src/analyses/staged/ClusterDsmemTheory.v`

Minimal target-level ISA specification (`src/spec/target/PtxClusterDsmem.v`) paired with derived
proofs (`src/analyses/staged/ClusterDsmemTheory.v`) generalizing KCert's 2-CTA cluster geometry
(`PtxClusterWf.v`, `PtxClusterPremises.v`) to general Hopper (`sm_90a`) thread-block clusters and
cross-CTA DSMEM without modifying existing 2-CTA premises:

- **Cluster Geometry & Hopper Limits**:
  - `cluster_dims`, `cluster_size` (`cx * cy * cz`), `is_pow2_cluster_size` (`{1, 2, 4, 8, 16}`).
  - `valid_hopper_cluster_dims` (`1 <= cx, cy, cz` and `cluster_size <= 16`, Hopper non-portable
    limit) and `valid_portable_cluster_dims` (`cluster_size <= 8`, portable CC 9.0+ limit), with
    decidable boolean checkers and reflection lemmas.
  - Linear CTA cluster rank `linear_cta_rank` (`x + cx * (y + cy * z)`) with bounds and
    injectivity (`linear_cta_rank_bound`, `linear_cta_rank_injective`).
  - Grid divisibility `valid_cluster_grid` (`grid_x mod cx = 0`, etc.) and
    `grid_total_divisible_by_cluster`.
- **Cross-CTA DSMEM Mapping (`mapa.shared::cluster`)**:
  - `dsmem_addr smem_bytes peer_rank smem_offset = peer_rank * smem_bytes + smem_offset`.
  - Inverse decoding (`dsmem_addr_decode`), injectivity (`dsmem_addr_injective`), bounds
    (`dsmem_addr_bound`), and local SMEM identity (`dsmem_addr_local_eq`).
- **Asynchronous Split-Barrier Phase-State Machine**:
  - Operations: `DsmemLocalStore`, `DsmemLocalLoad`, `DsmemRemoteLoad`, `DsmemRemoteStore`,
    `DsmemLocalAddRemote`, `DsmemRemoteMbarArrive`, `ClusterBarrierArrive`, `ClusterBarrierWait`.
  - Operational semantics (`dsmem_step`, `dsmem_steps`) faithfully models Hopper's split
    `barrier.cluster.arrive` / `barrier.cluster.wait` across arbitrary CTA interleavings;
    `DsmemLocalAddRemote` operationally reads both local SMEM and peer DSMEM and stores their sum
    to local SMEM while recording all three memory accesses (`op_accesses`) for conflict checking.
- **Main Theorems in `src/analyses/staged/ClusterDsmemTheory.v`** (all `Closed under the global context`, 0 `Admitted`, 0 custom axioms):
  - `dsmem_addr_injective`: distinct `(peer_rank, smem_offset)` pairs map to distinct flat DSMEM
    addresses.
  - `cluster_dsmem_phase_race_free`: phase-separated DSMEM accesses across CTAs are data-race-free
    under Hopper's cluster-barrier happens-before relation (`cb_hb`).
  - `cluster_dsmem_barrier_visibility`: local SMEM stores in phase `p` followed by
    `barrier.cluster.arrive` + `barrier.cluster.wait` are observed with exact values by any peer
    CTA's `mapa.shared::cluster` + `ld.shared::cluster` in phase `p + 1`.
  - `cluster_dsmem_remote_store_disjoint_safe`: concurrent `st.shared::cluster` +
    `mbarrier.arrive.shared::cluster` to disjoint peer SMEM slices are race-free, preserve every
    written slice independently of interleaving, and account for every remote mbarrier arrival.
  - `cluster_2cta_special_case`: relates `(2, 1, 1)` cluster geometry, `PtxClusterWf.clayout`
    slot/role counts, and `PtxClusterPremises.ra_effect` on `DsmemRemoteMbarArrive`.

### 2. Verified Protocols & Checker: `src/analyses/staged/ClusterDsmemProtocol.v`

- **Decidable Protocol Checker (`cluster_dsmem_protocol_ok`)**: validates Hopper cluster dims,
  positive SMEM size, matched split barriers with uniform cluster-wide barrier counts, balanced
  in-bounds DSMEM accesses and remote mbarrier arrivals (forbidding `DsmemRemoteMbarArrive` inside
  the split-barrier window `a = S w`), Hopper `CLUSTER_EXIT` barrier bracketing (requiring every
  remote DSMEM access or remote mbarrier arrival to be followed by a closing `ClusterBarrierArrive`
  + `ClusterBarrierWait` before CTA exit), and absence of same-phase cross-CTA read-write /
  write-write conflicts.
- **General Soundness (`cluster_dsmem_protocol_sound`)**: any accepted protocol is deadlock-free
  at every reachable configuration, DSMEM race-free on every reachable trace, satisfies Hopper
  `CLUSTER_EXIT` bracketing (`ev_arr_phase e < B` for all remote events), and satisfies cross-CTA
  barrier visibility.
- **Executable Negative Controls**:
  - `neg_cluster_exit_remote_after_final_wait_rejected`: rejects a remote DSMEM load after the
    final `ClusterBarrierWait`.
  - `neg_remote_mbar_in_split_window_rejected`: rejects `DsmemRemoteMbarArrive` placed between
    `ClusterBarrierArrive` and `ClusterBarrierWait`.
- **Protocol 1 — Multi-CTA Ring Exchange (`ring_exchange_protocol`, `cluster_ring_exchange_sound`)**:
  parameterized by `N in {2, 4, 8, 16}`; every CTA `r` reads peer `(r + step) mod N` across
  `N - 1` barrier-separated rounds (each closed by `ClusterBarrierArrive` + `ClusterBarrierWait`)
  with proven bijective peer permutation, deadlock-freedom, race-freedom, and exact payload
  visibility (`payload ((r + step) mod N)`).
- **Protocol 2 — Operational Cluster-Wide Tree Reduction (`cluster_reduction_protocol`, `cluster_reduction_sound`)**:
  parameterized by `k in {1, 2, 3, 4}` (`N = 2^k in {2, 4, 8, 16}`); initializes local SMEM slot 0
  with `partial_val r` and operationally combines per-CTA partial buffers across `N` CTAs in `k`
  DSMEM rounds via `DsmemLocalAddRemote` (zero precomputed sum constants and zero global memory
  intermediate traffic), proving deadlock-freedom, race-freedom, exact per-stage dynamically
  computed `tree_sum partial_val (S s) r`, and final CTA 0 DSMEM slot equality to
  `list_sum (map partial_val (seq 0 N))`.

All main theorems across `ClusterDsmemTheory.v` and `ClusterDsmemProtocol.v` are verified
`Closed under the global context` via `Print Assumptions`.

## GH200 (`sm_90a`) Litmus Suite

- Source: [gh200_cluster_dsmem_litmus.cu](gh200_cluster_dsmem_litmus.cu)
- Recorded GH200 JSON: [gh200_cluster_dsmem_litmus.json](gh200_cluster_dsmem_litmus.json)

The litmus harness exercises `cluster_dims(4, 1, 1)`, `cluster_dims(8, 1, 1)`, and
`cluster_dims(16, 1, 1)` via `cudaLaunchKernelExC` with `cudaLaunchAttributeClusterDimension`,
enabling `cudaFuncAttributeNonPortableClusterSizeAllowed = 1` and querying
`cudaOccupancyMaxPotentialClusterSize` for non-portable 16-CTA clusters, scaling cluster counts so
`num_clusters * cluster_dim <= 128` fits comfortably on 132-SM GH200, and emitting structured JSON
to `argv[1]` (or `stdout`). It emits inline Hopper PTX instructions:
`mov.u32 %0, %cluster_ctarank`, `mov.u32 %0, %cluster_nctarank`, `mapa.shared::cluster.u32`,
`ld.shared::cluster.u32`, `st.shared::cluster.u32`, `barrier.cluster.arrive.aligned`, and
`barrier.cluster.wait.aligned`.

| Kernel | What it validates | Expected GH200 outcome |
|---|---|---|
| `ring_exchange_kernel` | `N - 1` barrier-separated DSMEM ring rounds (`ring_exchange_protocol`) | `mismatches = 0` (`PASS`) |
| `disjoint_remote_store_kernel` | Concurrent `st.shared::cluster.u32` to disjoint slices of CTA 0 (`cluster_dsmem_remote_store_disjoint_safe`) | `mismatches = 0` (`PASS`) |
| `cluster_tree_reduction_kernel` | `log2(N)`-stage DSMEM halving tree reduction (`cluster_reduction_protocol`) | `device_mismatches = 0`, `host_mismatches = 0` (`PASS`) |
| `neg_control_missing_wait_kernel` | Negative control: CTA 0 omits `barrier.cluster.wait.aligned` before reading peers' DSMEM | `stale_reads > 0` (`EXPECTED_RACE_OBSERVED`) |

### Live GH200 (`sm_90a`) Results (`gh200_cluster_dsmem_litmus.json`)

Hardware: NVIDIA GH200 120GB (compute capability 9.0, 132 SMs).

| Cluster Dims | Clusters (`max_potential`) | Ring Exchange | Disjoint Remote Store | Tree Reduction (Device / Host) | Neg Control Missing Wait | Status |
|---|---|---|---|---|---|---|
| `(4, 1, 1)` | 32 (`8`) | `0` mismatches | `0` mismatches | `0` / `0` mismatches | `393,216` stale reads | **PASS** |
| `(8, 1, 1)` | 16 (`8`) | `0` mismatches | `0` mismatches | `0` / `0` mismatches | `458,752` stale reads | **PASS** |
| `(16, 1, 1)` | 8 (`16`) | `0` mismatches | `0` mismatches | `0` / `0` mismatches | `491,520` stale reads | **PASS** |

## Local Compile Verification (`sm_90a`)

Compiled locally with CUDA 13.0 (`nvcc` / `ptxas` V13.0.88):

```bash
nvcc -arch=sm_90a -O3 -std=c++17 -ptx --fmad=false docs/validation/phase4_clusters_dsmem/gh200_cluster_dsmem_litmus.cu -o /tmp/litmus.ptx
ptxas -arch=sm_90a -O3 --fmad=false -v /tmp/litmus.ptx -o /tmp/litmus.cubin
nvcc -arch=sm_90a -O3 -std=c++17 --fmad=false docs/validation/phase4_clusters_dsmem/gh200_cluster_dsmem_litmus.cu -o /tmp/litmus_bin
```

Results:
- **0 errors, 0 warnings, 0 `(C7515)` warnings**.
- **0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads** across all four entry points:
  - `ring_exchange_kernel`: 22 registers, 1 barrier, 512 bytes SMEM
  - `disjoint_remote_store_kernel`: 30 registers, 1 barrier, 8192 bytes SMEM
  - `cluster_tree_reduction_kernel`: 23 registers, 1 barrier, 2560 bytes SMEM
  - `neg_control_missing_wait_kernel`: 24 registers, 1 barrier, 512 bytes SMEM
- Verified PTX emission includes `mapa.shared::cluster.u32`, `ld.shared::cluster.u32`,
  `st.shared::cluster.u32`, `barrier.cluster.arrive.aligned`, and `barrier.cluster.wait.aligned`.
