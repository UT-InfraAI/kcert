# Phase 2 Hardware Primitive Validation (Hopper GH200 & Ampere A100)

Live device litmus results supporting the Phase 2 conditional hardware premises in:

- `src/spec/target/PtxStMatrix.v` (`h100_stmatrix_conformance`)
- `src/spec/target/PtxReduxSync.v` (`a100_redux_sync_conformance`, `h100_redux_sync_conformance`)
- `src/spec/profiles/h100_v0/MmaNumerics.v` (`h100_mma_half_envelope_parameters`)
- `src/spec/target/WgmmaFp16Numerics.v` (`h100_wgmma_fp16_parameters`)
- `src/spec/profiles/h100_v0/MmaFp8Numerics.v` (`h100_wgmma_e5m2_numerical_conformance`, `h100_wgmma_e4m3_e5m2_numerical_conformance`, `h100_wgmma_e5m2_e4m3_numerical_conformance`)

All device records in this directory (`gh200.json`, `a100.json`) have been scrubbed of hostnames, GPU UUIDs, and local filesystem paths. Reproducible litmus sources are checked in alongside the records:

- `gh200_phase2_litmus.cu` (`nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false gh200_phase2_litmus.cu -o gh200_phase2_litmus`)
- `a100_redux_litmus.cu` (`nvcc -arch=sm_80 -O3 a100_redux_litmus.cu -o a100_redux_litmus`)

## Summary of Results

### 1. `stmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16` (`gh200.json`, `sm_90a`)

Validated exact byte placement in 128-byte swizzled shared memory (`StMatrixTheory.stmatrix_smem_addr` / `PtxStMatrix.stmatrix_lane_to_mrc`) and exact bit-for-bit round-trip with `ldmatrix.sync.aligned.m8n8.x{1,2,4}{.trans}.shared.b16`:

| Variant | SMEM Placement Mismatches | `ldmatrix` Round-Trip Mismatches | Status |
| :--- | ---: | ---: | :--- |
| `m8n8.x1` | 0 | 0 | PASS |
| `m8n8.x1.trans` | 0 | 0 | PASS |
| `m8n8.x2` | 0 | 0 | PASS |
| `m8n8.x2.trans` | 0 | 0 | PASS |
| `m8n8.x4` | 0 | 0 | PASS |
| `m8n8.x4.trans` | 0 | 0 | PASS |

**Negative controls (deliberate protocol violations):**
- Wrong `.trans` flag (`stmatrix.x4` -> `ldmatrix.x4.trans`): **128 / 128** register mismatches observed.
- Wrong swizzle (`stmatrix.x4` with 128B swizzle read via unswizzled pointers): **224** SMEM halfword mismatches, **112** `ldmatrix` register mismatches observed.

### 2. Hopper FP16 MMA Envelope (`gh200.json`, `sm_90a`)

- **Instruction:** `mma.sync.aligned.m16n8k16.row.col.f16.f16.f16.f16`
- **Envelope:** `h100_mma_half_envelope_parameters` (`K = 16`, `denominator = 1024`, `flush_noise = 17179869184`, `allowances = 19`)
- **Coverage:** 2,048 tiles (`262,144` total outputs, `257,630` guarded outputs with `mma_half_guardb = true`).
- **Result:** **0 violations**, worst `|actual - ideal| / budget = 2.577e-02`, worst `|actual - ideal| / norm = 1.711e-03`.

### 3. Hopper FP16 & FP8 `wgmma` Numerics (`gh200.json`, `sm_90a`)

Validated `262,144` guarded FP32 outputs per instruction across unit, cancellation/truncation-pileup, mixed subnormal/normal (FP8), and general random inputs:

| Instruction | Guarded / Total Outputs | Envelope Violations | Worst Rel. Error (`|err| / norm`) | Worst `|err| / budget` |
| :--- | ---: | ---: | ---: | ---: |
| `wgmma.mma_async.sync.aligned.m64n64k16.f32.f16.f16` | 262,144 / 262,144 | 0 | `2.138e-07` | `8.967e-02` |
| `wgmma.mma_async.sync.aligned.m64n64k32.f32.e5m2.e5m2` | 262,144 / 262,144 | 0 | `1.349e-03` | `1.376e-01` |
| `wgmma.mma_async.sync.aligned.m64n64k32.f32.e4m3.e5m2` | 262,144 / 262,144 | 0 | `1.859e-03` | `1.214e-01` |
| `wgmma.mma_async.sync.aligned.m64n64k32.f32.e5m2.e4m3` | 262,144 / 262,144 | 0 | `1.711e-03` | `1.740e-01` |
| `wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e5m2` | 262,144 / 262,144 | 0 | `1.598e-03` | `1.538e-01` |
| `wgmma.mma_async.sync.aligned.m64n8k32.f32.e4m3.e5m2` | 262,144 / 262,144 | 0 | `1.652e-03` | `1.583e-01` |
| `wgmma.mma_async.sync.aligned.m64n8k32.f32.e5m2.e4m3` | 262,144 / 262,144 | 0 | `1.329e-03` | `1.715e-01` |

**Negative control (`wgmma_fp16` subnormal operands):** `8,192 / 8,192` outputs rejected by `wgmma_fp16_operandb` guard.

### 4. `redux.sync.{add,min,max}.{u32,s32}` (`a100.json` `sm_80` & `gh200.json` `sm_90a`)

Validated 4,108 warps per device (12 adversarial edge warps + 4,096 random/boundary-mixed warps = `131,456` lane checks per op across all 6 ops, plus warp-uniformity checks):

| Device | Arch | Warps Tested | Mismatches (all 6 ops) | Uniformity Mismatches | Status |
| :--- | :--- | ---: | ---: | ---: | :--- |
| NVIDIA A100 80GB PCIe | `sm_80` | 4,108 | 0 | 0 | PASS |
| NVIDIA GH200 120GB | `sm_90a` | 4,108 | 0 | 0 | PASS |

**Negative controls (signed vs. unsigned contrast on `INT_MIN = 0x80000000` / `-1 = 0xffffffff`):**
- `redux.sync.min.s32` vs. `redux.sync.min.u32`: **32 / 32** lane mismatches observed on both A100 (`a100.json`) and GH200 (`gh200.json`).
- `redux.sync.max.s32` vs. `redux.sync.max.u32`: **32 / 32** lane mismatches observed on both A100 (`a100.json`) and GH200 (`gh200.json`).
