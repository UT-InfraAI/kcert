# GH200 validation bundle (2026-12-16)

This record closes three open Hopper (`h100@v0`, `sm_90a`) validation items on a live NVIDIA GH200 120GB (compute capability 9.0, 132 SMs, driver 615.71.09), built with the pinned CUDA 12.3.107 toolkit (`-arch=sm_90a`).

## 1. Restated `h100-wgmma-sw128-shift/v2` litmus ([swizzle-shift-v2.json](swizzle-shift-v2.json))

Ran `test/native/check_h100_wgmma_swizzle_shift.py --rounds 16 --seed 20261116`, asserting mode 1 (base offset `0`, shifts `0..6`, N in `{32, 64}`, generic and TMA placement) with the relative-map negative control:

| Mode (base offset field) | Rows | Premise rows (`j in 0..6`) | Mismatches vs premise (`v2`) | Mismatches vs relative map |
| --- | ---: | ---: | ---: | ---: |
| `premise-base-offset-0` (`0`, **v2**) | 32 | 28 | **0** (all 5,505,024 elements match; shift 7 also 0) | 5,480,730 (all 24 `j != 0` negative-control rows fail cleanly) |
| `diagnostic-base-offset-j` (`j`, refuted v1) | 32 | 28 | 5,480,730 (matches only at `j = 0`) | 0 |
| `diagnostic-wrong-base-offset` (`(j + 1) & 7`) | 32 | 28 | 5,480,712 (matches only at `j = 7`, where `(j + 1) & 7 = 0`) | 6,261,404 |

- **Result:** **Validated on GH200.** `premise_failures = 0` (28/28 premise rows, 5,505,024 elements checked) and `negative_control_unexpected_passes = 0` (24/24 non-zero shift rows failed the relative-map negative control).

## 2. `h100-tma-bulk-store/v1` litmus and negative-control sensitivity ([tma-bulk-store-v1.json](tma-bulk-store-v1.json), [tma-bulk-store-sensitivity.json](tma-bulk-store-sensitivity.json))

Ran `test/native/check_h100_tma_bulk_store.py --diagnostics --rounds 40 --seed 20261115` (4 tensor shapes x 1 and 2 blocks/SM x with/without concurrent streaming kernel):

| Mode | Runs | Failing runs | `stale_or_later_epoch` | `other_mismatch` | `guard_changed` | Tensor words checked |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `protocol` (40 rounds) | 16 | **0** | 0 | 0 | 0 | 986,350,080 |
| `control-no-wait-read` (10 rounds) | 16 | **2** | **16,022,416** | 0 | 0 | 246,587,520 |
| `diagnostic-no-final-wait` (10 rounds) | 16 | 0 | 0 | 0 | 0 | 246,587,520 |
| `control-overwrite-after-issue` (10 rounds) | 16 | **16** | **8,926,448** | **186,686,784** | 0 | 246,587,520 |

Auxiliary targeted sensitivity check (`20` rounds on `[1020, 128, 8]`, box `[64, 128, 1]`, 20,889,600 tensor words per mode):

| Mode | Mismatches | Poison words observed | Guard words changed |
| --- | ---: | ---: | ---: |
| `protocol_with_post_wait_poison` (poison written after `wait_group.read 0`) | **0** | 0 | 0 |
| `neg_overwrite_no_wait_read` (immediate poison overwrite without `wait_group.read`) | **20,236,800** | **20,236,800** | 0 |
| `neg_missing_fence_after_write` (generic stores without `fence.proxy.async.shared::cta`) | 0 | 0 | 0 |
| `neg_unclipped_extent` (tensor map encoded 64 words wider than tensor) | **53,252** | 0 | **80** |

- **Result:** **Validated with confirmed probe sensitivity.** All 16 protocol runs (986,350,080 words) passed with 0 failures; `control-no-wait-read` caught 16,022,416 stale-epoch words across 2 runs; `control-overwrite-after-issue` caught 195,613,232 corrupted words across all 16/16 runs; and the auxiliary sensitivity check confirmed both reads-before-reuse detection (20,236,800/20,889,600 poison words) and out-of-bounds guard detection (80 guard words changed).

## 3. On-device GH200 resource limits & 4-sub-partition register check ([gh200-limits.json](gh200-limits.json))

Queried both `cudaGetDeviceProperties` and `cuDeviceGetAttribute` on the live GH200 and verified every architectural limit modeled in `src/spec/profiles/h100_v0/Limits.v` and `Resources.v`:

- `compute_capability = 9.0`, `multiProcessorCount = 132`, `warpSize = 32`
- `maxThreadsPerBlock = 1024`, `maxThreadsDim = (1024, 1024, 64)`, `maxGridSize = (2147483647, 65535, 65535)`
- `maxThreadsPerMultiProcessor = 2048`, `maxBlocksPerMultiProcessor = 32`
- `regsPerBlock = 65536`, `regsPerMultiprocessor = 65536`
- `sharedMemPerBlock = 49152`, `sharedMemPerBlockOptin = 232448`, `sharedMemPerMultiprocessor = 233472`, `reservedSharedMemPerBlock = 1024`
- **Live opt-in dynamic shared memory check:** launching with `232,448` bytes succeeded and passed its SMEM readback checksum; requesting `233,472` bytes was refused with `cudaErrorInvalidValue`, confirming the 1 KB per-block CUDA reservation.
- **Live 4-sub-partition register allocation check (`--maxrregcount=200`):**
  - Heavy kernel compiled to `199` registers/thread (`6,400` registers/warp rounded to 256):
    - `256` threads (8 warps, `51,200 <= 65,536`): launched cleanly (`err = 0`, occupancy `1` block/SM).
    - `288` threads (9 warps; flat `57,600 <= 65,536`, but 4-sub-partition `12 * 6,400 = 76,800 > 65,536`): **refused with `cudaErrorLaunchOutOfResources` (code 701)**, occupancy `0` blocks/SM.
  - Control kernel compiled to `167` registers/thread (`5,376` registers/warp; 4-sub-partition at 288 threads = `64,512 <= 65,536`): launched cleanly at `288` threads (`err = 0`, occupancy `1` block/SM).

These finite observations support the `h100@v0` premises and resource limits on GH200; premises remain explicit hypotheses of the Rocq theorems that rely on them.
