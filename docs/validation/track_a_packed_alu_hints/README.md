# Track A: Packed `f16x2`/`bf16x2` SIMD ALU, L2 Cache/Eviction Hints, and `h100@v0` FP16 MMA Validation

Validation evidence for:
1. **Packed `f16x2` / `bf16x2` SIMD ALU**: minimal ISA specification [PtxPackedFp16Alu.v](../../../src/spec/target/PtxPackedFp16Alu.v) (127 LOC, 0 proofs/axioms) and derived lane-independence / two-scalar refinement theory [PackedFp16AluTheory.v](../../../src/analyses/staged/PackedFp16AluTheory.v).
2. **L2 Cache & Eviction Policy Hints**: minimal ISA specification [PtxCacheHints.v](../../../src/spec/target/PtxCacheHints.v) (92 LOC, 0 proofs/axioms) and derived semantic erasure theory [CacheHintsTheory.v](../../../src/analyses/staged/CacheHintsTheory.v).
3. **`h100@v0` FP16 MMA Capability & `"h100-mma-fp16/v1"` Policy**: capability enablement in [Capabilities.v](../../../src/spec/profiles/h100_v0/Capabilities.v) (`capability_f16_mma_m16n8k16 := true`, `h100_f16_mma_selected`) and end-to-end 19-allowance policy soundness in [H100Fp16MmaPolicyTheory.v](../../../src/analyses/staged/H100Fp16MmaPolicyTheory.v).

## Artifacts

- [a100_packed_alu_hints_litmus.cu](a100_packed_alu_hints_litmus.cu): Live A100 (`sm_80`) CUDA/PTX litmus harness verifying packed `f16x2` (7 ops) and `sm_80`-supported `bf16x2` (3 ops) against two independent scalar ops, exhaustive 16-bit cross-lane independence sweeps, 12 L2 cache/eviction/prefetch/`cp.async` hint modes against plain `ld.global.u32`, and live lane-swap corruption negative control.
- [a100_packed_alu_hints_litmus.json](a100_packed_alu_hints_litmus.json): Scrubbed live A100 (`sm_80`) results, `ptxas -arch=sm_80` vs `-arch=sm_90a` negative-control matrix, and `sm_90a` compile verification metadata.
- [gh200_packed_alu_hints_litmus.cu](gh200_packed_alu_hints_litmus.cu): Self-contained Hopper / GH200 (`sm_90a`) CUDA/PTX litmus harness extending coverage to all 14 packed ops (adding Hopper-only `add.rn.bf16x2`, `sub.rn.bf16x2`, `mul.rn.bf16x2`, and `tanh.approx.bf16x2`), all 12 L2 cache/eviction/`cp.async` hint modes, and a `bf16x2` lane-swap negative control.
- [gh200_packed_alu_hints_litmus.json](gh200_packed_alu_hints_litmus.json): Scrubbed live NVIDIA GH200 120GB (`sm_90a`, 132 SMs, CUDA 12.5) hardware execution results — **all 14 packed ops (`2,059,008` lane comparisons + `1,835,008` cross-lane sweep checks), all 12 cache-hint erasure modes (`3,145,728` words / `12 MiB`, `0` mutations), and `65,536/65,536` Hopper-only `add.rn.bf16x2` lane-swap negative control passed with `0` mismatches**.

## Live A100 (`sm_80`) Results (`a100_packed_alu_hints_litmus.json`)

Hardware: NVIDIA A100 80GB PCIe (compute capability 8.0, 108 SMs, CUDA 13.0, `nvcc` 13.0).

### Part A: Packed `f16x2` / `bf16x2` vs Two Scalar Ops + Cross-Lane Independence

Each operation was evaluated on **73,536 packed pairs** (**147,072 scalar lane evaluations**: 8,000 structured special-value combinations spanning `+0.0`, `-0.0`, smallest/largest subnormals, normals, `±max_finite`, `±Inf`, canonical and payload `NaN`s, plus 65,536 pseudo-random 32-bit pairs) and an exhaustive **131,072-check cross-lane sweep** (sweeping all 65,536 16-bit bit patterns in the opposite lane in both directions).

| Packed PTX Op | Scalar PTX Op | Packed Trials (Lane Evals) | Bitwise Mismatches | Cross-Lane Sweep Mismatches | Status |
| --- | --- | ---: | ---: | ---: | --- |
| `add.rn.f16x2` | `add.rn.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `sub.rn.f16x2` | `sub.rn.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `mul.rn.f16x2` | `mul.rn.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `fma.rn.f16x2` | `fma.rn.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `max.f16x2` | `max.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `min.f16x2` | `min.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `tanh.approx.f16x2` | `tanh.approx.f16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `fma.rn.bf16x2` | `fma.rn.bf16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `max.bf16x2` | `max.bf16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |
| `min.bf16x2` | `min.bf16` | 73,536 (147,072) | **0** | **0** / 131,072 | **PASS** |

Total live A100 packed ALU checks: **1,470,720 lane comparisons + 1,310,720 cross-lane sweep checks, 0 mismatches**.

### Part B: L2 Cache & Eviction Policy Hints Semantic Erasure

Each hint mode loaded a 1 MiB (262,144 × `u32`) deterministic buffer and checked 100% bitwise equality against plain `ld.global.u32` plus zero mutations to the source buffer:

| Hint Mode | Words Checked (Bytes) | Mismatches vs Plain | Source Mutations | Status |
| --- | ---: | ---: | ---: | --- |
| `plain_ld_global_u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `ld.global.L2::64B.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `ld.global.L2::128B.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `ld.global.L2::256B.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `prefetch.global.L1 + ld.global.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `prefetch.global.L2 + ld.global.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `createpolicy.L2::evict_first + ld.global.L2::cache_hint.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `createpolicy.L2::evict_last + ld.global.L2::cache_hint.L2::128B.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `createpolicy.L2::evict_normal + ld.global.L2::cache_hint.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `createpolicy.L2::evict_unchanged + ld.global.L2::cache_hint.L2::256B.u32` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `cp.async.ca.shared.global.L2::128B (16B)` | 262,144 (1 MiB) | **0** | **0** | **PASS** |
| `cp.async.cg.shared.global.L2::256B (16B)` | 262,144 (1 MiB) | **0** | **0** | **PASS** |

Total live A100 cache-hint erasure checks: **3,145,728 words (12 MiB), 0 mismatches, 0 source mutations**.

### Part C: Failing Negative Controls

1. **Live lane-swap corruption (`add.rn.f16x2`)**: swapping `(lo, hi)` on 65,536 asymmetric pairs yielded **65,536 / 65,536 mismatches (100% caught)**, confirming full harness sensitivity.
2. **Compile-time `ptxas -arch=sm_80` rejection of Hopper-only `bf16x2` instructions**:
   - `add.rn.bf16x2`: `sm_80` REJECTED (`Feature 'add.bf16x2' requires .target sm_90 or higher`), `sm_90a` ACCEPTED.
   - `sub.rn.bf16x2`: `sm_80` REJECTED (`Feature 'sub.bf16x2' requires .target sm_90 or higher`), `sm_90a` ACCEPTED.
   - `mul.rn.bf16x2`: `sm_80` REJECTED (`Feature 'mul.bf16x2' requires .target sm_90 or higher`), `sm_90a` ACCEPTED.
   - `tanh.approx.bf16x2`: `sm_80` REJECTED (`Feature 'tanh.bf16x2' requires .target sm_90 or higher`), `sm_90a` ACCEPTED.

## Observed SASS (`cuobjdump --dump-sass`)

- **`sm_80` binary**: `HADD2`, `HMUL2`, `HFMA2`, `HFMA2.BF16_V2`, `HMNMX2`, `HMNMX2.BF16_V2`, `MUFU.TANH.F16`, `LDG.E.LTC64B`, `LDG.E.LTC128B`, `LDG.E.LTC256B`, `CCTL.E.PF1`, `CCTL.E.PF2`, `LDGSTS.E.LTC128B.128`, `LDGSTS.E.BYPASS.LTC256B.128`.
- **`sm_90a` binary**: all of the above plus Hopper-native `HADD2.BF16_V2`, `HMUL2.BF16_V2`, `HFMA2.MMA.BF16_V2`, and `MUFU.TANH.BF16` (compiled with 0 errors, 0 warnings).

## Reproduction

```bash
# Live A100 (sm_80)
nvcc -gencode arch=compute_80,code=sm_80 -O3 -Xptxas=--fmad=false -Xcompiler=-Wall,-Wextra \
  docs/validation/track_a_packed_alu_hints/a100_packed_alu_hints_litmus.cu -o /tmp/a100_packed_alu_hints_litmus
/tmp/a100_packed_alu_hints_litmus

# Hopper / GH200 (sm_90a) compile verification (and execution on sm_90a hardware)
nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false -Xcompiler=-Wall,-Wextra \
  docs/validation/track_a_packed_alu_hints/gh200_packed_alu_hints_litmus.cu -o /tmp/gh200_packed_alu_hints_litmus
```
