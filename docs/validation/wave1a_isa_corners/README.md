# Wave 1A: `sm_80` / `sm_90a` ISA Corners & A100 Scalar Approx Parity Validation

This directory records the hardware validation artifacts for Wave 1A:

1. **Hopper Warpgroup 2:4 Sparse MMA** (`wgmma.mma_async.sp.sync.aligned.m64nNk32.{f32.f16.f16, f32.bf16.bf16}` and `wgmma.mma_async.sp.sync.aligned.m64nNk64.f32.e4m3.e4m3`):
   - Spec: `src/spec/target/WgmmaSparse.v`
   - Derived Theory: `src/analyses/wgmma/WgmmaSparseTheory.v`
2. **Hopper In-Kernel Dynamic TMA Descriptor Mutation** (`tensormap.replace` + `tensormap.cp_fenceproxy` + 2-stage `fence.proxy.tensormap::generic.{release,acquire}.gpu`):
   - Spec: `src/spec/target/TmaTensormapReplace.v`
   - Derived Theory: `src/analyses/staged/TmaTensormapReplaceTheory.v`
3. **Hopper/Ampere `sin.approx.f32` / `cos.approx.f32` SFU Envelopes & A100 `div.approx.f32` Scalar Epilogue Parity**:
   - Specs: `src/spec/profiles/a100_v0/Division.v`, `src/spec/target/PtxSinCosApprox.v`
   - Derived Theory: `src/analyses/staged/ScalarApproxParityTheory.v`

---

## 1. Live A100 (`sm_80`) Scalar Approx Parity Litmus

- Source: `a100_scalar_approx_parity_litmus.cu`
- Archived scrubbed result: `a100_scalar_approx_parity_litmus.json`
- Device: NVIDIA A100 80GB PCIe (`sm_80`, Compute Capability 8.0)
- Compile command (`0` errors, `0` warnings, `0` spills):
  ```bash
  nvcc -gencode arch=compute_80,code=sm_80 -O3 -Xptxas=--fmad=false \
       -Xcompiler=-Wall,-Wextra -Xptxas=-v \
       a100_scalar_approx_parity_litmus.cu -o /tmp/a100_scalar_approx_parity_litmus
  ```

### Summary of Live A100 Results (`all_passed: true`)

| Instruction | Inputs Tested | Formal Envelope | Max Observed Error / Steps | Violations | Negative Control |
| --- | ---: | --- | --- | ---: | --- |
| `div.approx.f32` | 4,194,304 pairs (`\|a\|<2^127`, `b in [1, 2^126]`) | `<= 2` FP32 steps from RNE quotient | `2` steps (`0`: 3,258,889; `1`: 932,534; `2`: 2,881; `>2`: 0) | 0 | 3-step perturbation detected |
| `rsqrt.approx.f32` | 1,048,576 positive normals | `rel_err <= 8990688 / 2^46` (`1.2777e-7`) | `1.2467e-7` (`0x01020000 -> 0x5eb39f18`) | 0 | Perturbation detected |
| `tanh.approx.f32` | 1,050,617 normals + 2,055 specials | `rel_err <= 2^-11` (`4.8828e-4`) + exact specials | `1.1126e-5` (`0x3f17040f -> 0x3f07a268`) | 0 | Perturbation detected |
| `sin.approx.f32` | 2,097,152 words (1,046,523 in `[-2*pi,2*pi]`, 1,569,785 in `[-2^16,2^16]`, 4,107 specials) | `2^-20` (`[-2*pi,2*pi]`), `2^-6` (`[-2^16,2^16]`), `[-1,1]` + exact specials | `6.5047e-7` (`[-2*pi,2*pi]`), `8.7745e-3` (`[-2^16,2^16]`) | 0 | Perturbation detected |
| `cos.approx.f32` | 2,097,152 words (1,046,523 in `[-2*pi,2*pi]`, 1,569,785 in `[-2^16,2^16]`, 4,107 specials) | `2^-20` (`[-2*pi,2*pi]`), `2^-6` (`[-2^16,2^16]`), `[-1,1]` + exact specials | `6.8331e-7` (`[-2*pi,2*pi]`), `8.6504e-3` (`[-2^16,2^16]`) | 0 | Perturbation detected |

---

## 2. GH200 (`sm_90a`) ISA Corners Litmus (Compile-Verified)

- Source: `gh200_isa_corners_litmus.cu`
- Status: Compile-verified cleanly for `sm_90a` with CUDA 13.0 (`nvcc 13.0.88`), ready for batched GH200 execution.
- Compile command (`0` errors, `0` warnings, `0` spills):
  ```bash
  nvcc -gencode arch=compute_90a,code=sm_90a -O3 -Xptxas=--fmad=false \
       -Xcompiler=-Wall,-Wextra -Xptxas=-v \
       gh200_isa_corners_litmus.cu -o /tmp/gh200_isa_corners_litmus -lcuda
  ```

### `ptxas -v` Resource Summary (`sm_90a`)

| Kernel | Registers | Barriers | Shared Memory | Stack / Spills |
| --- | ---: | ---: | ---: | --- |
| `kern_wgmma_sp_m64n16k32_f16` | 39 | 1 | 2,048 B | 0 B stack, 0 B spill stores/loads |
| `kern_tma_tensormap_replace_switch` | 31 | 0 | 1,160 B | 0 B stack, 0 B spill stores/loads |
| `kern_hopper_sincos_approx` | 16 | 0 | 0 B | 0 B stack, 0 B spill stores/loads |

### Tests Covered
1. `wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16`: positive verification spanning all 6 strictly ordered 2:4 pairs `(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)` with `fence.proxy.async.shared::cta` + 128B-swizzled `B`, plus valid-ordered wrong-metadata negative control.
2. In-kernel dynamic TMA descriptor mutation: `tensormap.replace.tile.global_address.shared::cta.b1024.b64` + `tensormap.cp_fenceproxy.global.shared::cta.tensormap::generic.release.gpu.sync.aligned` + `fence.proxy.tensormap::generic.acquire.gpu` (with `fence.proxy.async.shared::cta` ordering generic SMEM sentinel writes and `mbarrier.init` before async TMA writes), switching a 2D `16x16` `uint32_t` TMA descriptor from Buffer A to Buffer B mid-kernel after `mbarrier` drain and verifying exact tile reception of both buffers.
3. Hopper SFU `sin.approx.f32` & `cos.approx.f32`: 2,097,152 words spanning `[-2*pi, 2*pi]` (`2^-20`), `[-2^16, 2^16]` (`2^-6`), large normals (`[-1, 1]`), subnormals, `±0`, `±Inf`, NaNs, and perturbation negative controls.

## Live GH200 (`sm_90a`) Execution Results

Recorded in [`gh200_isa_corners_litmus.json`](gh200_isa_corners_litmus.json) on NVIDIA GH200 120GB (`sm_90a`, `all_passed: true`):

- **`wgmma.mma_async.sp.sync.aligned.m64n16k32.f32.f16.f16`**: `0/1024` mismatches (`0.0` max abs error) across all 6 ordered 2:4 pairs; wrong-metadata negative control caught (`999` mismatches, max error `55.0`).
- **Dynamic `tensormap.replace` + 2-stage cross-proxy fence**: `0/256` mismatches on Buffer A and `0/256` mismatches on Buffer B after mid-kernel descriptor switch (`256/256` distinct elements).
- **Hopper `sin.approx.f32` & `cos.approx.f32`**: `2,097,152` words each, `0` violations (`sin` max err `6.24e-7`, `cos` max err `6.78e-7` on `[-2*pi, 2*pi]`, both `< 2^-20`; wide-range max err `8.70e-3` / `8.75e-3`, both `< 2^-6`; negative controls detected).
