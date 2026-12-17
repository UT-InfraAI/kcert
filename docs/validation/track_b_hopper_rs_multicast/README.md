# Track B Hopper (`sm_90a`) Litmus Suite: Register-A (`RS`) `wgmma`, `f16` Accumulator, and Multi-CTA 2D TMA Multicast

Self-contained CUDA/PTX litmus harness (`gh200_wgmma_rs_multicast_litmus.cu`) validating the Hopper (`sm_90a`) specifications and theorems introduced in Track B:

- `src/spec/target/WgmmaRsAndFp16Acc.v` and `src/analyses/wgmma/WgmmaRsAndFp16AccTheory.v`
- `src/spec/target/TmaClusterMulticast.v` and `src/analyses/staged/TmaClusterMulticastTheory.v`

> **Note on `src/analyses/staged/PingPongEpilogueExt.v`:** `PingPongEpilogueExt.v` is a formal companion module verified over Phase 2's hardware-validated `stmatrix` and `TmaBulkStore` premises; it is not directly executed by this 6-kernel RS+multicast litmus harness.

## Covered Tests

1. **`wgmma.mma_async.sync.aligned.m64n16k16.f32.f16.f16` (RS mode)**: Loads `A` (`64 x 16` FP16) into 4 `.b32` registers per thread using the exact `wgmma_rs_a16_lane` fragment map and `B` (`16 x 16` FP16) into 128B-swizzled SMEM; checks `D` against a CPU FP64 reference.
2. **`wgmma.mma_async.sync.aligned.m64n16k16.f32.bf16.bf16` (RS mode)**: Same `wgmma_rs_a16_lane` register-A layout for BF16 operands with FP32 accumulator; checks against a CPU FP64 reference.
3. **`wgmma.mma_async.sync.aligned.m64n16k16.f16.f16.f16` (`f16` accumulator, RS mode)**: Loads `A` via `wgmma_rs_a16_lane` and initializes/extracts the packed 4-register `f16x2` accumulator via `wgmma_d_f16_lane`; checks every output entry against the linear budget `(20 / 1024) * norm + 2^-14`, which is a stricter lower bound on the compounded Coq `accumulation_error_budget` under `h100_wgmma_fp16_acc_parameters` (`20` allowances with denominator `2^10` and flush noise `2^-14`).
4. **`wgmma.mma_async.sync.aligned.m64n16k32.f32.e4m3.e4m3` (RS mode)**: Loads `A` (`64 x 32` FP8 E4M3FN) into 4 `.b32` registers per thread using the exact `wgmma_rs_a8_lane` fragment map and verifies `D` against a CPU FP64 E4M3FN reference.
5. **Multi-CTA 2D TMA Multicast (`cluster_dims(2,2,1)` and `cluster_dims(4,2,1)`)**: Issues `cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes.multicast::cluster` from row leaders (`x == 0`) with `tma_row_multicast_mask(cx, cy, y)` and column leaders (`y == 0`) with `tma_col_multicast_mask(cx, cy, x)`, verifying exact tile reception on every CTA in the cluster.
6. **Negative Control (Wrong Multicast Mask)**: Launches `cluster_dims(2,2,1)` where row leaders intentionally pass `bad_mask = (1u << rank)` (omitting peer CTAs at `x == 1`). Verifies senders receive the tile (`0` mismatches) while omitted peer CTAs receive `0` bytes and retain the `0xDEAD0000` sentinel (`256` mismatches each), completing cleanly via cluster barrier without hanging.

## Build and Run

Compile-verify locally for Hopper (`sm_90a`):

```bash
nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false -Xptxas=-v \
  -Xcompiler=-Wall,-Wextra gh200_wgmma_rs_multicast_litmus.cu \
  -o gh200_wgmma_rs_multicast_litmus -lcuda
```

Direct PTX assembly check:

```bash
nvcc -ptx -arch=sm_90a -O3 --fmad=false gh200_wgmma_rs_multicast_litmus.cu -o litmus.ptx
ptxas -arch=sm_90a -O3 --fmad=false -v litmus.ptx -o /dev/null
```

Execute on an NVIDIA Hopper (`sm_90a`, e.g., GH200 / H100) host:

```bash
./gh200_wgmma_rs_multicast_litmus
```

## Local `ptxas -arch=sm_90a` Compile Verification Summary

All 6 entry functions compile cleanly with `0` errors, `0` warnings, and `0` register spills (`0 bytes stack frame, 0 bytes spill stores, 0 bytes spill loads`):

| Kernel | Registers | Barriers | Shared Memory | Stack / Spills |
| --- | ---: | ---: | ---: | --- |
| `kern_wgmma_rs_f16_f32` | 38 | 1 | 2048 B | 0 / 0 / 0 |
| `kern_wgmma_rs_bf16_f32` | 38 | 1 | 2048 B | 0 / 0 / 0 |
| `kern_wgmma_rs_f16_f16acc` | 34 | 1 | 2048 B | 0 / 0 / 0 |
| `kern_wgmma_rs_e4m3_f32` | 38 | 1 | 2048 B | 0 / 0 / 0 |
| `kern_tma_2d_multicast_pos` | 18 | 1 | 2056 B | 0 / 0 / 0 |
| `kern_tma_2d_multicast_neg_bad_mask` | 14 | 1 | 1032 B | 0 / 0 / 0 |

## Live GH200 (`sm_90a`) Hardware Results ([`gh200_wgmma_rs_multicast_litmus.json`](gh200_wgmma_rs_multicast_litmus.json))

Executed live on NVIDIA GH200 120GB (`sm_90a`, CUDA 12.5, `nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false`):

| Test | Hardware Result | Status |
| --- | --- | --- |
| `wgmma.mma_async` RS `m64n16k16.f32.f16.f16` | `max_err = 0.000e+00`, `mismatches = 0` | **PASS** |
| `wgmma.mma_async` RS `m64n16k16.f32.bf16.bf16` | `max_err = 0.000e+00`, `mismatches = 0` | **PASS** |
| `wgmma.mma_async` RS `m64n16k16.f16.f16.f16` (`f16`-acc) | `max_err / budget = 0.0160`, `violations = 0` | **PASS** |
| `wgmma.mma_async` RS `m64n16k32.f32.e4m3.e4m3` | `max_err = 0.000e+00`, `mismatches = 0` | **PASS** |
| 2D TMA Multicast `cluster(2, 2, 1)` | `total_mismatches = 0` | **PASS** |
| 2D TMA Multicast `cluster(4, 2, 1)` | `total_mismatches = 0` | **PASS** |
| Negative Control: wrong multicast mask `cluster(2, 2, 1)` | `per_cta_mismatches = [0, 256, 0, 256]` (omitted peers retained sentinel) | **PASS** |
