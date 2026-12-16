# Phase 2A Hardware Primitive Validation (Hopper GH200 & Ampere A100)

Live device litmus results supporting the Phase 2A conditional hardware premises in:

- `src/spec/target/PtxStMatrix.v` (`h100_stmatrix_conformance`)
- `src/spec/target/PtxReduxSync.v` (`a100_redux_sync_conformance`, `h100_redux_sync_conformance`)
- `src/spec/profiles/h100_v0/MmaNumerics.v` (`h100_mma_half_envelope_parameters`)
- `src/spec/target/WgmmaFp16Numerics.v` (`h100_wgmma_fp16_parameters`)
- `src/spec/target/MmaFp8Numerics.v` (`e5m2_mma_spec`, `e4m3_e5m2_mma_spec`, `fp8_mma_k32_parameters`)

All device records in this directory (`gh200.json`, `a100.json`) have been scrubbed of hostnames, GPU UUIDs, and local filesystem paths.

## Summary of Results

### 1. `stmatrix.sync.aligned.m8n8.x{2,4}{.trans}.shared.b16` (`gh200.json`, `sm_90a`)

Validated exact byte placement in 128-byte swizzled shared memory (`stmatrix_smem_addr` / `stmatrix_lane_to_mrc`) and exact bit-for-bit round-trip with `ldmatrix.sync.aligned.m8n8.x{2,4}{.trans}.shared.b16`:

| Variant | SMEM Placement Mismatches | `ldmatrix` Round-Trip Mismatches | Status |
| :--- | ---: | ---: | :--- |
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
- **Coverage:** 2,048 tiles (structured unit, minimum normal `0x0400`, cancellation stress, rounding pileup, wide exponent dynamic range, and random zero-or-normal FP16 inputs) = `262,144` total outputs, `262,097` guarded outputs (`mma_half_guardb = true`).
- **Result:** **0 violations**, worst `|actual - ideal| / budget = 2.591e-02`, worst `|actual - ideal| / norm = 4.851e-04`.

### 3. Hopper FP16 & FP8 `wgmma` Numerics (`gh200.json`, `sm_90a`)

Validated 64 tiles (`262,144` FP32 outputs each) across unit, cancellation/truncation-pileup, mixed subnormal/normal (FP8), and general random inputs:

| Instruction | Outputs Checked | Envelope Violations | Worst Rel. Error (`|err| / norm`) | Worst `|err| / budget` |
| :--- | ---: | ---: | ---: | ---: |
| `wgmma.mma_async.sync.aligned.m64n64k16.f32.f16.f16` | 262,144 | 0 | `2.284e-07` | `9.578e-02` |
| `wgmma.mma_async.sync.aligned.m64n64k32.f32.e5m2.e5m2` | 262,144 | 0 | `6.208e-04` | `1.493e-01` |
| `wgmma.mma_async.sync.aligned.m64n64k32.f32.e4m3.e5m2` | 262,144 | 0 | `7.755e-04` | `1.865e-01` |

### 4. `redux.sync.{add,min,max}.{u32,s32}` (`a100.json` `sm_80` & `gh200.json` `sm_90a`)

Validated 4,108 warps per device (12 adversarial edge warps covering `0`, `UINT_MAX`, `INT_MAX`, `INT_MIN`, `INT_MAX + 1`, `UINT_MAX + 1`, `INT_MIN + (-1)`, alternating extremes, negative progressions, powers of two + 4,096 random/boundary-mixed warps = `131,456` lane checks per op across all 6 ops, plus warp-uniformity checks):

| Device | Arch | Warps Tested | Mismatches (all 6 ops) | Uniformity Mismatches | Status |
| :--- | :--- | ---: | ---: | ---: | :--- |
| NVIDIA A100 80GB PCIe | `sm_80` | 4,108 | 0 | 0 | PASS |
| NVIDIA GH200 120GB | `sm_90` | 4,108 | 0 | 0 | PASS |
