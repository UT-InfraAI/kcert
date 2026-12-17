# Track D Validation: FP64 DMMA (`m8n8k4`), Indirect Gather/Scatter-Add, Varlen `cu_seqlens`, and GH200 NVLink-C2C ATS (`ScopeSys`)

This directory archives the hardware litmus harnesses and validation results for Track D:

- Indirect memory access & varlen bounds specification: [`src/spec/ir/IndirectAccess.v`](../../../src/spec/ir/IndirectAccess.v)
- Indirect memory access & varlen derived theory: [`src/analyses/staged/IndirectAccessTheory.v`](../../../src/analyses/staged/IndirectAccessTheory.v)
- FP64 DMMA & GH200 NVLink-C2C ATS specification: [`src/spec/target/MmaFp64AndAts.v`](../../../src/spec/target/MmaFp64AndAts.v)
- FP64 DMMA & GH200 ATS derived theory: [`src/analyses/staged/Fp64AndAtsTheory.v`](../../../src/analyses/staged/Fp64AndAtsTheory.v)

## 1. Live A100 (`sm_80`) Litmus Results

- Source: [`a100_dmma_gather_litmus.cu`](a100_dmma_gather_litmus.cu)
- Archived results: [`a100_dmma_gather_litmus.json`](a100_dmma_gather_litmus.json)
- Hardware: NVIDIA A100 80GB PCIe (compute capability `8.0`, `108` SMs), CUDA 13.0

Reproduce on an A100:

```bash
nvcc -gencode arch=compute_80,code=sm_80 -O3 -Xptxas=--fmad=false \
  docs/validation/track_d_dmma_indirect_ats/a100_dmma_gather_litmus.cu \
  -o /tmp/a100_dmma_gather_litmus
/tmp/a100_dmma_gather_litmus docs/validation/track_d_dmma_indirect_ats/a100_dmma_gather_litmus.json
```

### Summary of Live A100 Measurements

| Test | Configuration | Result |
| --- | --- | --- |
| `dmma_f64_exact_int_k4` | `mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64`, `K = 4` (exact integer `f64`) | **64/64 exact bit matches (`0` mismatches, `max_abs_err = 0.0`)** |
| `dmma_f64_exact_int_k16` | `K = 16` (4 chained DMMA steps, exact integer `f64`) | **64/64 exact bit matches (`0` mismatches, `max_abs_err = 0.0`)** |
| `dmma_f64_exact_int_k64` | `K = 64` (16 chained DMMA steps, exact integer `f64`) | **64/64 exact bit matches (`0` mismatches, `max_abs_err = 0.0`)** |
| `dmma_f64_fractional_k4` | `K = 4` (uniform random fractional `f64` vs CPU `std::fma` reference) | **64/64 exact bit matches (`0` mismatches, `max_abs_err = 0.0`)** |
| `dmma_f64_fractional_k16` | `K = 16` (uniform random fractional `f64` vs CPU `std::fma` reference) | **64/64 exact bit matches (`0` mismatches, `max_abs_err = 0.0`)** |
| `neg_ctrl_dmma_swapped_a_lanes_k4` | Negative control: swapped A lane map (`(lane % 4) + (lane / 16) * 4`, `(lane / 4) % 4`) | **64/64 mismatches (expected failure observed)** |
| `indirect_gather` | `65,536` tokens gathering from `extent = 64` with bounds guard `0 <= idx[i] < extent` | **65,536/65,536 exact (`0` mismatches)** |
| `indirect_scatter_add_atomic` | `65,536` colliding token updates (`~1,024` collisions/bucket) via `atomicAdd` into `64` buckets | **64/64 buckets exact (`0` mismatches)** |
| `indirect_scatter_nonatomic_neg` | Negative control: plain non-atomic `dst[idx[i]] += val[i]` on the same colliding indices | **64/64 buckets corrupted (lost updates observed)** |
| `varlen_cu_seqlens` | `32` variable-length sequences partitioning `8,686` tokens via monotone `cu_seqlens` | **32/32 sequences exact (`0` mismatches)** |

## 2. Live GH200 (`sm_90a`) DMMA + NVLink-C2C ATS Hardware Validation

- Source: [`gh200_dmma_ats_litmus.cu`](gh200_dmma_ats_litmus.cu)
- Archived results: [`gh200_dmma_ats_litmus.json`](gh200_dmma_ats_litmus.json)
- Hardware: NVIDIA GH200 120GB (`sm_90a`, `132` SMs, `concurrent_managed_access = 1`, `direct_managed_mem_access_from_host = 1`, `pageable_memory_access = 1`), CUDA 12.5
- **Live GH200 measurements (`passed: true`):**
  - Hopper `mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64` (`K = 16`): **`64/64` exact bit matches (`0` mismatches)**; swapped-lane negative control triggered **`63/64` mismatches**.
  - Grace-Hopper NVLink-C2C CPU<->GPU `ScopeSys` ATS bidirectional ping-pong (`4,096` rounds, alternating `SwRelAcq` on even rounds and `SwFenceFence` on odd rounds): **`0` CPU stale reads, `0` GPU stale reads**.
- Covers:
  1. Hopper `mma.sync.aligned.m8n8k4.row.col.f64.f64.f64.f64` using our exact proved lane maps (`dmma_f64_a_lane`, `dmma_f64_b_lane`, `dmma_f64_d_lane`) + swapped-lane negative control.
  2. Bidirectional Grace-Hopper NVLink-C2C CPU<->GPU coherent message passing over `cudaMallocManaged` unified allocations (`4,096` ping-pong rounds):
     - CPU->GPU via `__atomic_store_n(..., __ATOMIC_RELEASE)` -> GPU `ld.acquire.sys.global.u32`,
     - GPU->CPU via `st.release.sys.global.u32` (even rounds) and `fence.acq_rel.sys` + `st.relaxed.sys.global.u32` (odd rounds) -> CPU `__atomic_load_n(..., __ATOMIC_ACQUIRE)`.

Compile verification (`sm_90a`, CUDA 13.0):

```bash
nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas="-v,--fmad=false" \
  docs/validation/track_d_dmma_indirect_ats/gh200_dmma_ats_litmus.cu \
  -o /tmp/gh200_dmma_ats_litmus
```

- **Compilation status:** `0` errors, `0` warnings (including `0` `C7515` warnings), `0` stack frame bytes, `0` spill stores/loads across all 3 `sm_90a` entry points:
  - `gh200_dmma_m8n8k4_kernel`: `32` registers, lowers to native `DMMA.8x8x4` SASS.
  - `gh200_dmma_m8n8k4_swapped_negctrl`: `32` registers, lowers to native `DMMA.8x8x4` SASS.
  - `gh200_ats_sys_pingpong_kernel`: `26` registers, lowers to `LDG.E.STRONG.SYS` + `CCTL.IVALL` + `MEMBAR.ALL.SYS` + `STG.E.STRONG.SYS`.
