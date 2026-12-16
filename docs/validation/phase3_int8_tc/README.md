# Phase 3B Validation: INT8 Tensor Cores (Ampere A100 `mma.sync.m16n8k32` & Hopper GH200 `wgmma.m64nNk32`)

This directory archives the hardware litmus harnesses and validation artifacts for KCert's exact INT8 Tensor Core specifications:

- Target specification: [`src/spec/target/MmaInt8Numerics.v`](../../../src/spec/target/MmaInt8Numerics.v)
- Derived INT8 Tensor Core theory: [`src/analyses/ordered_gemm/MmaInt8Theory.v`](../../../src/analyses/ordered_gemm/MmaInt8Theory.v)
- Tiled GEMM refinement: [`src/analyses/ordered_gemm/Int8MmaTiling.v`](../../../src/analyses/ordered_gemm/Int8MmaTiling.v)

## 1. Proved Fragment Maps & Overflow Bounds

All four sign combinations `{s8, u8} x {s8, u8} -> s32` are modeled with exact two's-complement `s32` wrapping (`wrap_s32`):

| Sign Pair | Max Single Product `int8_max_prod` | Proved Safe `K` (`acc0 = 0`) | Largest `K mod 32 = 0` Safe Depth | First Overflow Witness (`acc0 = 0`) |
| --- | ---: | ---: | ---: | --- |
| `s8 x s8` | `16,384` | `K <= 131,071` | `131,040` (`4,095` tiles) | `K = 131,072` (`(-128)*(-128)` -> `+2^31` wraps to `-2^31`) |
| `s8 x u8` | `32,640` | `K <= 65,792` (exact `65,793`) | `65,792` (`2,056` tiles) | `K = 65,794` (`(-128)*255` -> `-2,147,516,160` wraps to `+2,147,451,136`) |
| `u8 x s8` | `32,640` | `K <= 65,792` (exact `65,793`) | `65,792` (`2,056` tiles) | `K = 65,794` (`255*(-128)` -> `-2,147,516,160` wraps to `+2,147,451,136`) |
| `u8 x u8` | `65,025` | `K <= 33,025` | `33,024` (`1,032` tiles) | `K = 33,026` (`255*255` -> `+2,147,515,650` wraps to `-2,147,451,646`) |

## 2. Live A100 (`sm_80`) Litmus Results

- Source: [`a100_int8_mma_litmus.cu`](a100_int8_mma_litmus.cu)
- Archived results: [`a100_int8_mma_litmus.json`](a100_int8_mma_litmus.json)
- Instruction family: `mma.sync.aligned.m16n8k32.row.col.s32.{s8,u8}.{s8,u8}.s32`
- Hardware: NVIDIA A100 80GB PCIe (compute capability 8.0), CUDA 13.0

Reproduce on an A100:

```bash
nvcc -O3 -arch=sm_80 docs/validation/phase3_int8_tc/a100_int8_mma_litmus.cu -o /tmp/a100_int8_mma_litmus
/tmp/a100_int8_mma_litmus docs/validation/phase3_int8_tc/a100_int8_mma_litmus.json
```

### Summary of Live A100 Measurements

- **Safe positive cases (`28` cases, `3,584` output cells):**
  - All 4 sign combinations (`s8 x s8`, `s8 x u8`, `u8 x s8`, `u8 x u8`) across full-range pseudorandom matrices at `K = 32, 256, 1024, 4096` (`16` cases), edge-value matrices (`-128, 127, 0, 1, 255, 254`) at `K = 32, 4096` (`8` cases), and tight boundary safe K-chains (`K = 131040` for `s8 x s8`, `K = 65792` for `s8 x u8` and `u8 x s8`, `K = 33024` for `u8 x u8`; `4` cases).
  - **Result:** `3,584 / 3,584` cells bitwise-exact against CPU `int64` reference (`0` mismatches), confirming exact agreement of `mma_int8_a_lane`, `mma_int8_b_lane`, `mma_int8_d_lane`, and `int8_mma_chain_no_overflow`.
- **Negative controls (`4` cases, `512` output cells):**
  - `neg_ctrl_acc0_overflow_u8_u8_k32`: `acc0 = INT32_MAX - 10`, `u8 x u8` all `1 x 1`, `K = 32` -> exact `int64 = 2,147,483,669`, A100 `s32 = -2,147,483,627`.
  - `neg_ctrl_kdepth_overflow_u8_u8_k33056`: `acc0 = 0`, `u8 x u8` all `255 x 255`, `K = 33,056` -> exact `int64 = 2,149,466,400`, A100 `s32 = -2,145,500,896`.
  - `neg_ctrl_kdepth_overflow_s8_s8_k131072`: `acc0 = 0`, `s8 x s8` all `(-128) x (-128)`, `K = 131,072` -> exact `int64 = 2,147,483,648`, A100 `s32 = -2,147,483,648`.
  - `neg_ctrl_kdepth_overflow_s8_u8_k65824`: `acc0 = 0`, `s8 x u8` all `(-128) x 255`, `K = 65,824` -> exact `int64 = -2,148,495,360`, A100 `s32 = +2,146,471,936`.
  - **Result:** `512 / 512` cells show genuine `s32` overflow mismatch vs `int64` (`0 / 512` exact `int64` matches), and `512 / 512` cells match the proved two's-complement model `wrap_s32`.

## 3. Live Hopper GH200 (`sm_90a`) WGMMA Litmus Results

- Source: [`gh200_wgmma_int8_litmus.cu`](gh200_wgmma_int8_litmus.cu)
- Archived results: [`gh200_wgmma_int8_litmus.json`](gh200_wgmma_int8_litmus.json)
- Instruction family: `wgmma.mma_async.sync.aligned.m64n16k32.s32.{s8,u8}.{s8,u8}` (valid Hopper INT8 `N` shapes: `8 <= N <= 32` with `N mod 8 = 0`, or `32 < N <= 256` with `N mod 16 = 0`)
- Hardware: NVIDIA GH200 120GB (compute capability `9.0`)

Local PTX / `ptxas` compilation verification (CUDA 13.0):

```bash
nvcc -arch=sm_90a -O3 -ptx docs/validation/phase3_int8_tc/gh200_wgmma_int8_litmus.cu -o /tmp/gh200_wgmma_int8_litmus.ptx
ptxas -arch=sm_90a -O3 --fmad=false -v /tmp/gh200_wgmma_int8_litmus.ptx -o /tmp/gh200_wgmma_int8_litmus.cubin
```

- **Compilation status:** `0` errors, `0` warnings (including `0` `(C7515)` warnings), `0` stack frame bytes, `0` spill stores/loads across all 8 instantiated `sm_90a` kernels (34–40 registers, 10,240 bytes shared memory), lowering to native `IGMMA.64x16x32.{S8,U8}.{S8,U8}` SASS instructions.

### Summary of Live GH200 Measurements

- **Safe positive cases (`28` cases, `28,672` output cells):**
  - Covers the same 28 safe cases (1,024 cells per `64 x 16` warpgroup tile) across all 4 sign combinations, random & edge inputs (`K = 32..4096`), and tight boundary safe K-depths (`K = 131040` for `s8 x s8`, `K = 65792` for `s8 x u8` and `u8 x s8`, `K = 33024` for `u8 x u8`).
  - **Result:** `28,672 / 28,672` cells bitwise-exact against CPU `int64` reference (`0` mismatches), confirming exact agreement of `wgmma_int8_d_lane` and `int8_wgmma_chain_no_overflow` on live Hopper silicon.
- **Negative controls (`4` cases, `4,096` output cells):**
  - `neg_ctrl_acc0_overflow_u8_u8_k32`: exact `int64 = 2,147,483,669`, GH200 `s32 = -2,147,483,627`.
  - `neg_ctrl_kdepth_overflow_u8_u8_k33056`: exact `int64 = 2,149,466,400`, GH200 `s32 = -2,145,500,896`.
  - `neg_ctrl_kdepth_overflow_s8_s8_k131072`: exact `int64 = 2,147,483,648`, GH200 `s32 = -2,147,483,648`.
  - `neg_ctrl_kdepth_overflow_s8_u8_k65824`: exact `int64 = -2,148,495,360`, GH200 `s32 = +2,146,471,936`.
  - **Result:** `4,096 / 4,096` cells show genuine `s32` overflow mismatch vs `int64` (`0 / 4,096` exact `int64` matches), and `4,096 / 4,096` cells match the proved two's-complement model `wrap_s32`.
