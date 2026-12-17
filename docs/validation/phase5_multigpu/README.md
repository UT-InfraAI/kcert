# Phase 5A: Multi-GPU NVLink Collective Synchronization & Premise Validation (`sm_80`)

Live 2× A100 NV12 hardware validation evidence for the multi-GPU collective synchronization model in [CollectiveSyncModel.v](../../../src/spec/machine/CollectiveSyncModel.v), the narrow PTX hardware premises `P_M1` (`a100_nvlink_sync_conformance` / `ClauseGenericSys`) and `P_M2` (`multigpu_signal_contract` + `launch_gen_epoch_separation`) in [PtxMultiGpuPremises.v](../../../src/spec/target/PtxMultiGpuPremises.v), the modular collective protocol checker and symbolic proofs in [MultiGpuProtocolChecker.v](../../../src/analyses/collective/MultiGpuProtocolChecker.v), [TwoShotAllReduceProtocol.v](../../../src/analyses/collective/TwoShotAllReduceProtocol.v), [TilePipelinedProtocol.v](../../../src/analyses/collective/TilePipelinedProtocol.v), and [RingCollectiveProtocol.v](../../../src/analyses/collective/RingCollectiveProtocol.v), the zero-TCB fine-grained necessity counterexamples in [CollectiveFineValidation.v](../../../src/analyses/collective/CollectiveFineValidation.v), and the order-independent FP32 reduction envelopes in [CollectiveFloatBounds.v](../../../src/analyses/collective/CollectiveFloatBounds.v) (building on [AtomicFloatReduction.v](../../../src/analyses/numerics/AtomicFloatReduction.v)).

## Artifacts

- [a100_nvlink_collective_litmus.cu](a100_nvlink_collective_litmus.cu): Self-contained 2-GPU CUDA/PTX litmus harness covering P2P topology probing, cross-GPU `.sys` message passing (pull, push, split-push), end-to-end Two-Shot NVLink AllReduce across 16 back-to-back launches, tile-pipelined `GEMM + ReduceScatter` with zero whole-GPU barrier between tiles, cross-GPU `atom.sys.global.add.f32`, and three live hardware negative controls (`.gpu` scope across GPUs, unsettled CTA `.sys` release, and missing collective exit bracket). Every spin loop is protected by a `clock64()` watchdog.
- [a100_nvlink_collective_litmus.json](a100_nvlink_collective_litmus.json): Structured live 2× A100 NV12 run record and `cuobjdump --dump-sass` verification results.

## Hardware & Toolchain

- **GPUs:** 2× NVIDIA A100 80GB PCIe (`sm_80`, compute capability 8.0, 108 SMs each, `cooperativeLaunch = 1`, 79.25 GiB HBM2e each)
- **Interconnect:** **NV12** (12 bonded NVLinks between GPU 0 and GPU 1, confirmed via `nvidia-smi topo -m`)
- **P2P Attributes:** `cudaDeviceCanAccessPeer = 1`, `cudaDevP2PAttrAccessSupported = 1`, `cudaDevP2PAttrNativeAtomicSupported = 1`, `cudaDevP2PAttrPerformanceRank = 0` bidirectionally (`0 <-> 1`)
- **Toolchain:** CUDA 13.0 (`nvcc V13.0.88`, driver 13000 / runtime 13000), compiled with `/usr/local/cuda-13.0/bin/nvcc -O3 -arch=sm_80`
- **Total Runtime:** `0.79 s` wall-clock (`0` spin-watchdog timeouts across all 8 tests)

## Live 2× A100 NV12 Results (`a100_nvlink_collective_litmus.json`)

| # | Test | Premise / Property Validated | Scale | Live A100 NV12 Result |
| --- | --- | --- | --- | --- |
| 1 | `p2p_topology_probe` | `P_M2` P2P access & native atomic attributes | GPU 0 ↔ GPU 1 (NV12) | `access=1`, `native_atomic=1` bidirectionally (**PASS**) |
| 2 | `mp_sys_cross_gpu_u32` | `P_M1` `ClauseGenericSys` (`st.release.sys` / `ld.acquire.sys`) | 32 pairs × 4,096 rounds × 3 modes = **393,216 trials** (3,145,728 words) | **0 stale reads, 0 timeouts (PASS)** |
| 3 | `neg_gpu_scope_cross_gpu` | Negative control: `.gpu` instead of `.sys` across GPUs | 32 pairs × 4,096 rounds × 3 modes = **393,216 trials** (6,291,456 words) | Pull: `0` stale; **Push: `1,029` stale; Split-Push: `878` stale (`1,907` total stale reads, expected failure observed)** |
| 4 | `neg_unsettled_cta_release` | Negative control (Trap 1): missing `CGpuSettle` (`unsettled_release_stale_counterexample`) | 32 groups × 1,024 rounds = **32,768 trials** (262,144 words/slice) | CTA 0 slice: `0` mismatches; **CTA 1 unsettled slice: `158,973` stale reads (expected failure observed)** |
| 5 | `twoshot_allreduce_2gpu` | End-to-end Two-Shot NVLink AllReduce + `P_M2` `launch_gen` shifted epochs | **16 back-to-back cooperative launches**, 65,536 elems/launch (2,097,152 rank-elems), zero signal reset/host sync | **0 `u32` mismatches, 0 `f32` exact/Higham mismatches, final epochs `(48, 48)`, max Higham ratio `0.9944` (PASS)** |
| 6 | `pipelined_gemm_rs_2gpu` | End-to-end Tile-Pipelined `GEMM + ReduceScatter` (`SettleCta`, zero grid barrier) | **64 tiles** (`16×16×64` GEMM + `u32`), 16 CTAs/GPU, `0` whole-GPU barriers | **0 `u32` mismatches, 0 `f32` mismatches, 0 timeouts (PASS)** |
| 7 | `neg_missing_exit_bracket` | Negative control (Trap 4): missing exit bracket (`missing_exit_bracket_fault_counterexample`) | 32 pairs × 1,024 rounds = **32,768 trials** (524,288 words) | **`524,288 / 524,288` poisoned `0xDEADBEEF` reads (expected failure observed)** |
| 8 | `atom_add_sys_cross_gpu_f32` | Cross-GPU `atom.sys.global.add.f32` vs Higham `gamma(K - 1) * sum_abs` | 4,096 elems × 32 CTAs/GPU × 2 GPUs (`K = 64`) × 8 trials = **32,768 checks** | **0 nonfinite, 0 envelope violations, max ratio `8.92%` (`4,091 / 4,096` elems showed live arrival-order bit variance) (PASS)** |

## Observed A100 (`sm_80`) SASS (`cuobjdump --dump-sass`)

Verified directly on the compiled `sm_80` binary:

1. **Cross-GPU `.sys` vs `.gpu` scope lowering (`mp_sys_cross_gpu_u32` vs `neg_gpu_scope_cross_gpu`):**
   ```text
   // kernel_mp_sys_producer / kernel_mp_sys_consumer (0 stale reads across 393,216 trials):
   MEMBAR.ALL.SYS ;
   STG.E.STRONG.SYS [R2.64], R13 ;
   LDG.E.STRONG.SYS R12, [R6.64] ;
   CCTL.IVALL ;

   // kernel_neg_gpu_producer / kernel_neg_gpu_consumer (1,907 stale reads on Push + Split-Push):
   MEMBAR.ALL.GPU ;
   STG.E.STRONG.GPU [R2.64], R9 ;
   LDG.E.STRONG.GPU R10, [R6.64] ;
   CCTL.IVALL ;
   ```
   - **Honest microarchitectural observation:** On A100 NV12, `neg_gpu_scope_cross_gpu` observed `0` stale reads on the *pull* placement (where GPU 0 writes to its own HBM/L2 and `MEMBAR.ALL.GPU` orders GPU 0's local L2 visibility while GPU 1's `LDG.E.STRONG.GPU` + `CCTL.IVALL` invalidates GPU 1's L1). However, on *push* (`1,029` stale reads) and *split-push* (`878` stale reads), `MEMBAR.ALL.GPU` does **not** drain posted cross-GPU NVLink egress writes to remote GPU 1's HBM/L2 before `STG.E.STRONG.GPU` publishes the signal—causing live memory reordering across NV12 that `MEMBAR.ALL.SYS` + `STG.E.STRONG.SYS` completely eliminates (`0` stale reads on the exact same placements).

2. **Two-Shot AllReduce (`kernel_twoshot_allreduce_2gpu`):**
   - Each of the 3 collective boundaries emits `SettleGrid` (`BAR.SYNC.DEFER_BLOCKING 0x0`, `MEMBAR.ALL.GPU`, `ATOMG.E.ADD.STRONG.GPU`, `LDG.E.STRONG.GPU`, `STG.E.STRONG.GPU`, `BAR.SYNC.DEFER_BLOCKING 0x0`) followed by `MEMBAR.ALL.SYS`, `STG.E.STRONG.SYS`, `LDG.E.STRONG.SYS`, and `CCTL.IVALL`.
   - All 16 back-to-back cooperative launches ran directly back-to-back in `stream[0]` and `stream[1]` with zero host sync and zero signal-buffer reset, advancing the symmetric signals monotonically from `0` to `48 = 3 * 16` with `0` mismatches.

3. **Tile-Pipelined `GEMM + ReduceScatter` (`kernel_pipelined_gemm_rs_2gpu`):**
   - Emits **only** `BAR.SYNC.DEFER_BLOCKING 0x0` (`SettleCta`) + `MEMBAR.ALL.SYS` + `STG.E.STRONG.SYS` + `LDG.E.STRONG.SYS` + `CCTL.IVALL`.
   - Confirmed **zero `MEMBAR.ALL.GPU` and zero `ATOMG.E.ADD.STRONG.GPU`** (zero intra-GPU grid barrier anywhere in the kernel).

4. **Cross-GPU FP32 Atomic Reduction (`kernel_atom_add_sys_f32`):**
   ```text
   ATOMG.E.ADD.F32.FTZ.RN.STRONG.SYS PT, R7, [R2.64], R7 ;
   ```
   - Note that `sm_80` lowers `atom.sys.global.add.f32` to `.FTZ.RN.STRONG.SYS` (flush-to-zero for subnormals). The test inputs are normal binary32 values (`|x_k| >= 6.25e-3`) outside the subnormal range, and across 32,768 concurrent 2-GPU reductions (`K = 64`), `4,091 / 4,096` elements exhibited real cross-GPU arrival-order bit variance while `0` violated Higham's `gamma(63) * sum_abs` envelope (max observed error ratio `8.92%`).
