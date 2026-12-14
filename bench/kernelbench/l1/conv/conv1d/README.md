# KernelBench FP32 standard 1D convolution

This study tracks [issue #359](https://github.com/ut-infraai/kcert/issues/359), part of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.Conv1d(64, 128, 3)` (stride 1, padding 0, dilation 1, groups 1, `bias=False`) to an FP32 input `[32,64,131072]` (1 GiB). The output is `[32,128,131070]` (2 GiB), and each output has 192 product terms (103.1 G FMAs in total).
[problem.json](problem.json) records the identities of the source, the evaluator and the MIT license at KernelBench `423217d9`.

**Status: TF32 path is a win on the current compiler.** The [original TF32 tensor-core section](#tf32-tensor-core-path-366) records 3.39 / 3.43 ms against 4.42 / 4.47 ms (eager, pinned TF32) and 4.52 / 4.60 ms (compile). Since #393 and #416 the compiler emits a different, checked TF32 kernel and no alignment prologue. [The current compiler (#570)](#the-current-compiler-570) records its checks and the #574 re-timing: 3.962 / 3.995 ms against eager at 4.352 / 4.377 ms, a 1.095–1.098× win on h100-host. The strict-FP32 study below is unchanged: the public compiler admits the faithful strict source and maps it with registered passes. Every original-shape output is bitwise exact. The best registered schedule nevertheless loses by more than an order of magnitude to the pinned reference. Two reasons are measured below:

1. The pinned reference uses TF32 tensor cores.
2. No registered pass expresses the input and weight register reuse that a compute-bound convolution needs.

## Pinned reference settings (TF32)

The pinned evaluator compares with `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` for FP32. It calls `set_seed(42)` before building the model on the CPU, then moves the model to the device.
**It sets no precision flags.** No file in KernelBench `423217d9` mentions `allow_tf32`, `cudnn.benchmark`, `cudnn.deterministic` or `set_float32_matmul_precision`.
With torch 2.11.0+cu128 and cuDNN 9.19.0, the pinned run therefore uses PyTorch's defaults:

| Flag | Pinned value |
| --- | --- |
| `torch.backends.cudnn.allow_tf32` (`cudnn.conv.fp32_precision`) | **True** (`'tf32'`) |
| `torch.backends.cuda.matmul.allow_tf32` | False |
| `torch.backends.cudnn.benchmark` / `deterministic` | False / False |

The profiler shows the dispatched cuDNN kernels:

- **Pinned (TF32 allowed):** `nchwToNhwcKernel` plus `sm80_xmma_fprop_implicit_gemm_tf32f32_tf32f32_f32_nhwckrsc_nchw_tilesize128x128x16_stage4_warpsize2x2x1_g1_tensor16x8x8`, which runs on TF32 tensor cores.
- **TF32 off:** `_5x_cudnn_ampere_scudnn_128x64_relu_interior_nn_v1`, an FP32 SIMT kernel.

Warmed `torch.compile(fullgraph=True)` calls the same cuDNN convolution. In both settings its output is bitwise equal to eager.

Both settings are measured below. The pinned TF32 setting is the reference that a completion must beat. The TF32-off setting is reported separately and does not replace it.

## Source and numerical boundary

The [source](source.mlir) flattens batch and output channel into a row `r = b*128 + oc`. Row `r` reads weight row `r mod 128` in the original `[OC, IC, 3]` layout.
Output `(r, j)` is a fold over 192 terms `t = ic*3 + k` with a `+0` FP32 carry: `acc = math.fma(w[oc, ic, k], x[b, ic, j+k], acc)`, with `ic` outer and `k` inner.
Each step rounds once (nearest-even). There is no reassociation, contraction change or fast-math flag.
The small checked capacity is 4 rows (2 batches × 2 output channels), 2 input channels and length 6. [workload.py](workload.py) generates the original shape with the same structure and caller conditions.
The [contract](contract.json) permits every row prefix from 0 up to capacity. It specifies initialized readonly input and weight views, which may alias each other, and a writable output separated from both. Input values are unrestricted. The compact [witness](witness.json) uses zero active rows only to establish satisfiability.

What the measurements show about this source:

- **TF32 off:** cuDNN's FP32 output is **bitwise equal** to the strict source trace on all 536,862,720 original-shape outputs, on both seeds. The `(k, ic)` order differs in 1.9 M of 2.1 M probed words.
- **Pinned TF32:** cuDNN's output differs from the strict trace in 536.8 M words, by up to 5.6e-4. **The strict source fails the pinned criterion against the TF32 reference on 106,999,495 outputs (19.9%).** The correctly rounded exact convolution fails on the same scale (6.69 M of 33.6 M outputs on two batches).
- **TF32 emulation:** on a probed slice, rounding x and w to TF32 with round-to-nearest, ties away from zero (`cvt.rna`), then accumulating the exact products in FP32 gives 0 criterion violations against the TF32 reference (max difference 2e-6, not bitwise). Truncation instead gives 1.39 M violations out of 2.1 M.

Under the pinned settings, therefore, no strict FP32 translation, exact or reordered, can satisfy the pinned criterion. A translation of the pinned reference must model TF32 input rounding, and numerical policy #243 does not cover TF32 today. The strict source is kept as the KDSL source, because it is the only source whose PyTorch correspondence (TF32 off) is bitwise. Both relations are recorded rather than choosing one silently. No universal PyTorch equivalence is claimed.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_conv1d_reference.py
python3 bench/problems/kernelbench_conv1d/run.py --narrow --unroll 48 --output OUT/model
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv1d/run.py --native --narrow --unroll 48 --output OUT/native
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv1d/experiment.py --output OUT/full \
  --plans n-b1024-t1-u48,n-b256-t1-u12 --label confirmed --seed 20261025 --repetitions 20 --rounds 2
```

The [reference](reference.py) reuses the #82 integer-rational binary32 FMA (IEEE rules for signed zeros, infinities and NaNs) and generalizes only the window and the channel sum. The [local tests](../../../../../test/local/test_conv1d_reference.py) cover the following:

- channel/tap order and batch/channel mapping;
- the NumPy row trace and the CPU/Torch FP64 TwoSum FMA emulations, against the rational oracle on 30,000 random triples plus the two original-shape counterexamples described below;
- the package pins, including the absence of precision flags in the pinned evaluator.

`run.py` checks 56 complete small callers per geometry against that oracle, for geometries 4×2×2×6 and 6×3×3×5, covering every byte of the input, weight, output and 4096-byte guards. There are 14 value families: the #82 families (uniform, mixed signs, zeros, negative-zero products and weights, subnormals, infinities, opposite infinities, infinity × 0, NaN, overflow, cancellation, fused rounding) plus a channel-order family. Each family runs with 0, 1, capacity−1 and capacity active rows. The native run repeats every caller at pointer residues 0 and 4, and NaN outputs are compared by class only. Every candidate is also rebuilt from the source and its registered history in a fresh compiler session.

`experiment.py` never writes the input to disk. It fills each batch on the device with `torch.rand` from a seeded CUDA generator (seed + batch index), which is the upstream `get_inputs` distribution. It then copies the pinned module weights into the resident weight buffer as a runtime input in their original layout.
The strict oracle is computed on the device. For each term it takes the exact FP64 product, applies FP64 TwoSum and round-to-odd, then rounds once to FP32. It is cross-checked bitwise against CPU NumPy on three complete rows and against the rational oracle at three positions of each row.
That device oracle originally used the #82 harness's TwoSum. The #82 code computes the error term as `(p - ap) + (c - bp)`, which swaps the virtual operands. At the original shape this gave 4 wrong words out of 536.9 M; for example, `fma(0x3ab07915, 0x3f7bf1c3, 0x3df0fa08)` gave `0x3df3b0be` instead of `0x3df3b0bd`. KDSL and cuDNN FP32 both agreed with the rational oracle on those words. This package uses the correct `(p - pv) + (c - cv)`, and both triples are regression tests. The #82 harness itself is unchanged; its published bitwise results compared outputs that were equal to its oracle.
After every validated launch the runner checks:

- all outputs bitwise against the strict oracle (required for KDSL);
- the pinned `allclose` against actual eager FP32 (required), and violation counts against actual eager TF32 (recorded);
- every input byte (each batch is regenerated and compared bitwise) and every weight byte;
- input and weight guards, plus inactive outputs and output guards (poison `0xA5`).

KDSL plans are also checked with 2049 active rows (a partial batch) and with 0 active rows.
Timing uses the shared resident harness with matched device-event scopes. Eager and warmed `torch.compile(fullgraph=True)` run the actual pinned model on the same resident input under each precision setting. Every native phase holds `/tmp/kcert-gpu.lock` on physical GPU 1.

## Results

**Strict FP32 status (#359): target not met.** At the original shape, the best registered exact strict schedule runs at **67.04 / 67.17 ms**. That is 15.1× slower than the faster pinned baseline (eager TF32, 4.44 ms) and 5.3× slower than the TF32-off FP32 baseline (eager, 12.66 / 12.74 ms). No compiler, proof or shared-layer file changed.

### Identities

- KDV starting revision: `b99b2ed32eeeeb29e8690413dc7af20533ca2aa4`.
- KernelBench `423217d9`, level 1 problem 67. Upstream source SHA-256 `d0ddb9f0…b205`, evaluator `b42ce126…7ee6`, license `fb5917dd…7b9e` (full hashes in [problem.json](problem.json)).
- Native public compiler `source_core` SHA-256 `441e61dffb73e0d84507c2a0d8c4da1ca2f0b208541929fd5f5ff66b02adcaec`; build identity `bc5f60a5ef40280c8a2a9311fa22c86b4605c9d518ae77da2987d63b2fda47cc`.
- Full-shape source SHA-256 `dc57d41b04d31ac236a3c3277b0fcec0245661609b1b7399e72b8f65a6746090`; contract `669d6416…e188`.
- Selected cubin SHA-256 `facb5209f839406a75d58b7cafdf51c0f1b0e0573df2dfaa72c38b58d15bab0a`; receipt `06b9d210c3239b2defd5fec1a8dc8d710b08ebc70b14b430ee6752d48880ed20`. Both confirmation processes verify it.
- Device: A100 80GB PCIe `GPU-REDACTED`, driver 580.178.04. Software: torch `2.11.0+cu128`, cuDNN 9.19.0, CUDA 12.3 backend with `fp_contract=off` and no fast math.

### Intake and schedule

The public compiler admits the faithful source with no new capability, including `math.fma`, the second readonly (weight) view and the 192-term fold.
The selected history consists of three registered passes:

1. `index.narrow_readonly` (i32) at the term fold `[9,5,0]`;
2. `loop.unroll_hint` 48 at `[9,5,0]`;
3. `loop.map_output_folds_tiled` `[4096,1024,1]` with `static_launch` at the row loop `[9]`.

It launches grid `[4096,1,1]` and block `[1024,1,1]`, one block per output row, with 32 registers and no spills, stack or shared memory.
Each 48-term unrolled body has 352 SASS instructions, of which 96 are `LDG` and 48 are `FFMA` (PTX). The schedule is therefore issue-bound on loads and address arithmetic, at about 7 instructions per FMA.
Fresh-process replay reconstructs every candidate from the source and its history.

### Correctness gates

- Native small checks pass all 112 complete callers on the modeled source, on the candidate and on the A100 at pointer residues 0 and 4, using the same plan shape (`[rows,4,1]`, unroll 48, i32).
- Compute Sanitizer memcheck reports 0 errors across 24 instrumented callers.
- At the original shape, each confirmation validates 4096, 2049 and 0 active rows. In every case:
  - all outputs match the strict oracle bitwise;
  - all 1,073,741,824 input bytes and 98,304 weight bytes are unchanged;
  - inactive outputs and the 4096-byte guards keep their poison value;
  - the pinned `allclose` against **TF32-off** eager holds with maximum difference 0.
- Against the **pinned TF32** eager output, the same exact result has 106,999,495 / 107,002,141 criterion violations (seeds 20261025 / 20261026). Every strict FP32 kernel has this boundary, as described in [the reference section](#pinned-reference-settings-tf32).
- TF32-off eager and compiled PyTorch outputs match the strict trace bitwise (0 differing words on both seeds).

### Performance

These are matched resident device-event medians: 40 interleaved samples per operation (2 rounds × 20, with 5 warmups per round). Only the benchmark process was active on GPU 1 (seed 20261025, seed 20261026).

| Seed | Selected KDSL `n-b1024-t1-u48` | Control `n-b256-t1-u12` | Eager TF32 (pinned) | Compile TF32 (pinned) | Eager FP32 | Compile FP32 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 20261025 | 67.043 (sd 0.70) | 74.840 | **4.438** (sd 0.07) | 4.540 | 12.658 | 12.827 |
| 20261026 | 67.167 (sd 0.56) | 74.936 | **4.438** (sd 0.06) | 4.522 | 12.736 | 12.801 |

All times are in ms. Synchronized host medians are 67.19/67.30 ms for KDSL, 4.45/4.44 ms for eager TF32 and 12.78/12.80 ms for eager FP32.

The screens use 6 or 8 samples per operation, and every plan passes the same complete validation. The label is `[n-]b<block>-t<tiles>[-u<unroll>]`, where `n` marks i32 narrowing; the unroll defaults to 3, and every plan uses 4096 row groups.

| Plan | Median (ms) |
| --- | ---: |
| **n-b1024-t1-u48** | **66.43** |
| n-b256-t1-u24 / u48 / u12 | 71.69 / 72.25 / 72.31 |
| b256-t1-u12 / u0 / u3 | 80.48 / 82.34 / 86.93 |
| b1024-t1 / b512-t1 / b128-t1 | 83.61 / 86.11 / 97.35 |
| b256-t2 / t4 / t8 | 92.71 / 94.08 / 89.14 |
| n-b256-t1 / n-b1024-t1 (u3) | 95.32 / 93.61 |
| n-b256-t1-u64 (192 is not a multiple of 64) | 136.17 |
| eager TF32 / compile TF32 | 4.34–4.45 / 4.75 |
| eager FP32 / compile FP32 | 11.72–12.76 / 12.08 |

Raw records: initial, screen1 and screen2. The selected emission, replay, construction and build receipt are also kept.

### Refused registered requests

These were probed on the small source:

- `loop.register_product` after `loop.map_output_folds_lanes [2,1,2,4]`: `unproved-premise` at every candidate site. Its checked fragment is the GEMM `A[m,k]·B[k,n]` form, and the conv operand `x[b*IC*L + ic*L + j + k]` is a sliding window.
- `gpu.coarsen_participants` and `gpu.coalesce_workgroups` after `source.own_complete_launch`: `unproved-premise`.
- `loop.warp_fold_tree` and `loop.vectorize`: `unproved-premise`.
- `memory.readonly_cache` of the weight view: accepted at the small shape, but `rewrite-rejected` at the original shape, where the view is 96 KiB (recorded in screen2).

## TF32 tensor-core path (#366)

**Status: target met in the pinned TF32 setting.** The pinned reference runs with PyTorch's default `cudnn.allow_tf32=True`. The registered TF32 path runs the original shape at **3.391 / 3.433 ms** (median device-event time, seeds 20261025 / 20261026). The pinned baselines are:

| Baseline | Seed 20261025 | Seed 20261026 | KDSL speedup |
| --- | --- | --- | --- |
| eager, pinned TF32 | 4.419 ms | 4.469 ms | 1.30× |
| warmed `torch.compile(fullgraph=True)`, pinned TF32 | 4.521 ms | 4.595 ms | 1.33× / 1.34× |
| eager, TF32 off (secondary) | 12.676 ms | 12.816 ms | |
| compile, TF32 off (secondary) | 12.720 ms | 12.913 ms | |

All five operations run on the same resident input, in matched device-event scopes, under the GPU 1 timing lock, with 20 repetitions × 2 rounds.

### Source, policy and schedule

The [TF32 source](source-tf32.mlir), generated by [tf32_workload.py](tf32_workload.py), is the #359 source with the declared rounding `tf32-rna/v1` spelled as integer operations on both operands. NaN maps to `0x7fc00000`; every other word becomes `(bits + 0x1000) & 0xffffe000`. Accumulation is the unchanged 192-step FP32 FMA chain from `+0`, `ic` outer and `k` inner. The contract and witness are the #359 ones.

The session is bound to the numerical policy `a100-tf32-mma/v1`. Its history is one registered pass, `contraction.tf32_mma/v1` with `[216]`, which maps the stage exactly. Contract-facts emission then selects the A100 `mma.sync.m16n8k8.f32.tf32` kernel described in [TF32 contraction](../../../../../docs/TF32_MMA_CONTRACTION.md).

The kernel uses grid 216 and block 256, with 214 registers, 36,896 bytes of static shared memory and no spills or stack. A grid screen gave 3.425 / 3.398 / 3.426 ms for 108 / 216 / 432 blocks (screen). A fresh process replays the candidate from the source and its history.

Identities:

| Item | SHA-256 |
| --- | --- |
| source (full shape) | `2edeb4538dc2f3bfde6313344c386ee92f9675cde0e328b4730c4afe311d4d72` |
| native compiler `source_core` | `662b12f48afee0e0a5dc4cdbc039e424eb79e4371a3ae23d8ea6a9d5bd25c170` |

The construction record holds both, and candidate and replay are kept.

### Numerical policy and proof

The completion criterion is the pinned evaluator's `allclose(atol=1e-4, rtol=1e-4)` against the **pinned TF32 reference**, actual eager under PyTorch defaults.

The formal relation is to the TF32 source, not to cuDNN. `source_api_tf32_mma_refinement` in [Tf32MmaNativeRefinement.v](../../../../../src/numerics/output/Tf32MmaNativeRefinement.v) proves that every published word is within `tc_output_budget` units of 2^-149 of the source word, and that unguarded tiles equal it. The budget is

```
ceil((tf32_source_budget(192, T) + tc_a100_budget(240, T)) / 2^149)
```

The proof assumes the device premise `a100_mma_tf32_numerical_conformance` ([envelope](../../../../../docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md)) and the progress premise `mma_tf32_native_responds`. Both are hypotheses, never axioms.

No universal PyTorch equivalence is claimed. On these inputs, eager TF32 and compile TF32 also stay within the declared budget of the source chain (0 outputs outside). TF32-off FP32 falls outside it on 78.7 M outputs.

### Correctness gates (each seed)

These checks ran at the original shape for 4096, 2049 and 0 active rows:

- **Declared budget, all outputs.** Every one of the 536,862,720 outputs lies within the declared budget of the TF32 source chain. The budget is evaluated on the device in FP64 from the exact TF32 products. The largest distance is 1.7% of the limit.
- **Exact integer contract, sampled.** 512 sampled outputs pass the exact integer contract of [mma_tf32_contract.py](../../../../../runtime/numerics/mma_tf32_contract.py): chained instruction envelope plus output budget. The worst use is 0.87% / 0.66% of the envelope.
- **Pinned criterion.** The pinned allclose against eager TF32 shows 0 violations, with a maximum difference of 1.07e-6. Against TF32-off FP32 there are 106,984,743 / 106,987,460 violations, recorded only.
- **Bitwise agreement.** 16.4 M outputs are bitwise equal to the source chain.
- **Guards.** Every tile satisfies the guard, so all of them run on tensor cores.
- **Memory unchanged.** All input bytes (regenerated), all weight bytes, the 4096-byte input, weight and output guards, and the inactive outputs are unchanged.

Separate small-caller checks also pass. test_tf32_mma_source_api.py covers exact model execution, refusals, strict sessions and replay. Native callers cover 66 runs over 3 geometries, 5 value families (including NaN, infinities, RNA ties, subnormals and an unguarded tile) and residues 0/4, from check_tf32_mma_conv1d_api.py. [test_conv1d_tf32.py](../../../../../test/local/test_conv1d_tf32.py) adds local tests.

Reproduce:

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_conv1d/experiment_tf32.py --output OUT/tf32 --grids 216 \
  --repetitions 20 --rounds 2 --seed 20261025 --samples 512 --label tf32-confirmed-seed20261025
```

## The current compiler (#570)

The current compiler no longer reproduces the #359 and #366 emissions above. Both differences come from intended, checked compiler changes. The records above are kept unchanged, and the new records are in evidence/570.

| Change | Merge | Effect on this package |
| --- | --- | --- |
| Alignment facts only above the natural element size (commit `f1f4a9ad`) | [#393](https://github.com/ut-infraai/kcert/pull/393) | The contract gives alignment 4 to f32 views, which is the element size. The pointer-alignment `llvm.intr.assume` prologue is therefore no longer emitted, in either the strict or the TF32 candidate. The commit records that this pointer-to-integer extraction stopped LLVM from selecting `ld.global.nc`. |
| TF32 printer upgrade (#396) | [#416](https://github.com/ut-infraai/kcert/pull/416) | The kernel has a 128-bit fetch tile loop under a runtime 16-byte alignment test and a 32-bit fallback loop, so `nvvm.mma.sync` appears 384 times instead of 192. It also adds pair-row B staging, vector I/O and 16-byte-aligned workgroup buffers. |

`experiment_tf32.py` still expected one tile loop and failed with "the TF32 tensor-core kernel was not selected". It now counts both loops, as `check_tf32_mma_conv1d_api.py` has done since #416.

**Bisect.** Compilers built from source at each merge give these emission hashes (record):

| Configuration | `43c72b46` (#371) | `7a27ea79` | `c24841f4` (#393) | `8e469afb` | `ab513ebd` (#416) | `744db02e` (main) |
| --- | --- | --- | --- | --- | --- | --- |
| strict `n-b1024-t1-u48` | `dc4c7260` (recorded) | `dc4c7260` | `11c9797e` | `11c9797e` | `11c9797e` | `11c9797e` |
| TF32 `[216]` | `73f4724d` (recorded, 192 `mma.sync`) | `73f4724d` | `514fcd64` | `514fcd64` | `5680ec63` (384 `mma.sync`) | `5680ec63` |

The #393 TF32 emission differs from the recording only in the 18 deleted prologue lines.

**Emission corpus.** emission_spec.py lists 7 recorded constructions:

- strict `n-b1024-t1-u48` and `n-b256-t1-u12`, and TF32 grids 108, 216 and 432, at the original shape;
- strict `n-b4-t1-u48` at the small shape;
- TF32 on a channels-8 shape, which takes the 32-bit fetch loop.

`study/compiler_requests/rowrun-packed-tiles/emissions.py --all-recorded` (or `--conv1d` alone) covers them. Each stage with a recorded emission (strict, TF32) reports `reproduces_recording`, and the summary lists every mismatch. On main, `--all-recorded` covers 279 configurations: the 272 of the #567 record, byte-identical to it, plus these 7 (record).

**Checks on the current compiler.** Native `source_core` is `185bb787459350802dfbaee12995f41d3409e40015258a35a33d26bf69383d86`.

- The TF32 kernel uses grid 216 and block 256, with 240 registers and 35,872 bytes of static shared memory, and no spills or stack (construction, replay).
- The strict kernel still uses 32 registers (construction, replay).
- Strict native small callers pass all 112 complete callers.
- TF32 native small callers pass 133 runs over 5 geometries, with a worst error ratio of 0.094 of the envelope.
- Compute Sanitizer memcheck reports 0 errors for strict (24 callers) and for TF32 (133 callers).
- At the original shape, with seeds 20261026 and 20261154 in a fresh process each and with 4096, 2049 and 0 active rows, every gate above passes:
  - TF32: 0 outputs outside the declared budget, with the largest distance at 1.7% / 1.75% of the limit. The sampled exact contract uses at most 0.66% / 0.84% of the envelope. The pinned allclose against eager TF32 has 0 violations, with a maximum difference of 1.07e-6.
  - Strict: every output is bitwise equal to the strict oracle.
  - All inputs, weights, guards and inactive outputs are unchanged.

**Timing (#574).** The kernel changed, so the #366 times above no longer describe it. The #570 records (`contended-*`) are kept for correctness only: another job shared GPU 1 and eager TF32 measured 9.5 ms. The re-timing below ran on **h100-host GPU 1**, an A100 80GB PCIe, rather than the original a100-host GPU. The device, driver, software versions, compiler identity, raw timing and validation records, and process samples are in the #574 manifest. Each seed and precision mode ran in a fresh process after 60 seconds with no GPU compute process; a two-second process sampler saw no foreign compute during the runs. Device-event values are medians of 40 measurements per run.

| Seed | TF32 KDSL ms | Eager TF32 ms | Compile TF32 ms | Faster baseline / KDSL |
| ---: | ---: | ---: | ---: | ---: |
| 20261026 | 3.962 | 4.352 | 4.427 | 1.098× |
| 20261154 | 3.995 | 4.377 | 4.434 | 1.095× |

| Seed | Strict `n-b1024-t1-u48` ms | Control `n-b256-t1-u12` ms | Eager FP32 ms | Compile FP32 ms |
| ---: | ---: | ---: | ---: | ---: |
| 20261026 | 66.137 | 73.731 | 12.515 | 12.582 |
| 20261154 | 66.484 | 74.260 | 12.551 | 12.596 |

Both TF32 seeds have zero allclose violations and zero outputs outside the declared source budget; both strict candidates are bitwise equal to the strict oracle. Input, weight, guard and inactive-output checks passed. The current compiler emits byte-identical TF32 and selected strict candidates to the #570 records. The TF32 win is smaller than the historical 1.30× result on a100-host; the two sets were measured on different hosts.

## Blockers

1. **Pinned reference = TF32 tensor cores.** Resolved by [#366](https://github.com/ut-infraai/kcert/issues/366); see the TF32 section above. For strict FP32 sources this remains a limit. The fold needs 103.1 G FMAs, so at A100's 19.5 TFLOP/s FP32 peak any FP32-FMA schedule needs at least 10.6 ms. That is 2.4× slower than the pinned 4.44 ms. The strict source also fails the pinned criterion against that reference. A win requires TF32 `mma.sync` with a TF32 numerical contract and source relation, tracked as capability child [#366](https://github.com/ut-infraai/kcert/issues/366).
2. **FP32 register/shared tiling.** This is the secondary, TF32-off setting. cuDNN's FP32 kernel already runs at about 83–89% of FP32 peak (12.7 ms per call, 11.86 ms of kernel time). Matching it needs each input element reused across output channels and each weight reused across positions, in registers or shared memory. No registered pass expresses this reuse for the conv window. The cooperative ordered-FP32 tiling request [#252](https://github.com/ut-infraai/kcert/issues/252) has this package recorded as its second consumer, with the window address form. Its own GEMM literal prototype is still 11–13% slower than PyTorch FP32.

The original input and oracle exist only in device memory. Scratch outputs were kept under `<outputs>/issue-359/` and deleted after the evidence was copied.
