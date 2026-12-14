# KernelBench FP32 GELU

This package tracks KernelBench Level 1 #26, the consumer of the declared FP32 error function of [issue #398](https://github.com/ut-infraai/kcert/issues/398). It is part of tracker [#264](https://github.com/ut-infraai/kcert/issues/264).

The pinned problem computes `torch.nn.functional.gelu(x)` with its default `approximate='none'` on a contiguous FP32 `[4096, 393216]` tensor from `torch.rand`. The input and the output each have 1,610,612,736 elements (6 GiB).
- The upstream model has SHA-256 `6c08367ffb8a4153714fb8390ece47d8f0294f9e2152245840f3a9764ac8b69b`.
- The evaluator, the license and the provenance are pinned to KernelBench revision `423217d9`.
- The criterion is `allclose(model, candidate, atol=1e-4, rtol=1e-4)`.

**Status: win.** The registered schedule `loop.parallelize` with `[3145728, 128]`, followed by `loop.vectorize`, passes public intake and fresh replay. It also passes complete original-shape checks, guarded native checks and a memcheck run. It is 1.0077× faster than warmed `torch.compile`, which is faster than eager PyTorch. This holds on two evaluator trials in the captured scope: 7.553 and 7.553 ms against 7.611 and 7.612 ms. The slowest KDSL sample (7.564 and 7.567 ms) is faster than the fastest compiled sample (7.600 and 7.597 ms). The [results](#registered-schedule-and-results) give the measurements.

## Source

[gelu.mlir](gelu.mlir) is the 64-element fixture. [workload.py](workload.py) generates the same source at any static capacity, including the original one:

```mlir
%x = memref.load %input[%i] : memref<64xf32>
%z = arith.mulf %x, %alpha : f32
%e = math.erf %z {kcert.arithmetic = "fp32-erf-approx/v1"} : f32
%h = arith.mulf %x, %half : f32
%w = arith.addf %fone, %e : f32
%y = arith.mulf %h, %w : f32
memref.store %y, %output[%i] : memref<64xf32>
```

- **Form:** `(x * 0.5) * (1 + erf(x * kAlpha))`, the constants and evaluation order of PyTorch's CUDA kernel: `kAlpha = fl32(M_SQRT1_2) = 0x3F3504F3`, and `x * 0.5` first. On GPU 1 (torch 2.11.0+cu128), eager GELU equals `(x*0.5)*(1+torch.erf(x*0.70710678))` bitwise on `torch.rand` inputs.
- **Error function:** the declared `fp32-erf-approx/v1` of #398 (#402). Its contract is `|E - erf z| <= 2^-22 |erf z| + 2^-150`, with `E = ±1` exactly for `|z| >= 4`. The printed expansion branches on `|z| < 1`; the common path has 8 FP32 operations. The unannotated, other-version, cross-profile and `afn` forms are refused.
- **Caller contract:** any FP32 input encoding, four-byte alignment, and an active count from zero through capacity. The output is write-only. Inactive output bytes and allocation tails stay observable.
- **Observation:** `arithmetic-nan-outputs/v1`. Finite outputs must have exact bits. Output NaNs are compared by class.
- **No specialization:** the branch is part of the declared erf for every input. The original inputs lie in `[0, 1)`, so `|z| < 0.71` and every lane takes the small branch; no input reaches the large branch (`large_path_inputs = 0` in each trial summary). The guarded small checks below cover both branches, saturation, and mixed branches within one vector group.

## Numerical policy

All KDSL stages are exact refinements of this source. The policy relates the source to exact GELU. It is derived only from the declared erf bound, the declared exact value `E = ±1` for `|z| >= 4`, and one rounding per strict operation, and checked exactly by [test/local/test_gelu_erf_policy.py](../../../../../test/local/test_gelu_erf_policy.py) for every erf result the declared bound permits:

```text
|Y - g| <= 2^-23 |g| + 2^-22 min(|x|, 6) + 2^-147,   g = 0.5 x (1 + erf(x / sqrt 2)).
```

The bound is below 1/64 of the evaluator's `1e-4 + 1e-4 |g|`. On both original trials every KDSL word meets it; the largest ratio of error to bound is 0.311, evaluated in binary64 with `torch.erf`.

## Independent references

- [workload.py](workload.py) holds an independent NumPy/`fmaf` trace.
- oracle.c is a separate C trace for complete outputs (`-fno-fast-math -ffp-contract=off`). [oracle.py](oracle.py) builds it and checks it against the Python trace on 600,064 words before each use.

## Small checks

- **Intake** (small, original capacity): admission, refusal probes, the native observation, both registered stages, fresh-process replay and modeled small callers against the independent trace.
- **Guarded native callers** (summary, checks): source, parallel and vector receipts; active counts 0, 1, 3, 4, 5, 17, 63 and 64; pointer residues 0/4/8/12 mod 16; complete allocation bytes and external guards. The witness has negative, zero, subnormal, infinite, NaN and positive inputs in every vector group, and inputs on both sides of the erf small/large switch and of saturation. 32 callers, 96 launches pass, plus three production-wrapper calls.
- **Memcheck:** the same 96 launches under `compute-sanitizer --tool memcheck --launch-timeout 0` report 0 errors (log, summary).

## Registered schedule and results

Start from the source at the original capacity, `fixture(FULL)`:

```python
compiler.apply(compiler.propose('loop.parallelize', [5], integers=[3145728, 128]))
compiler.apply(compiler.propose('loop.vectorize', [12], integers=[4]))
```

- **Passes:** both are existing registered passes; no compiler change was needed.
- **Reconstruction:** the experiment reconstructs every candidate in a fresh process before building it.
- **Native code** (emission, PTX, SASS, inspection): `ld.global.v4`/`st.global.v4` and `LDG.E.128`/`STG.E.128`. No `.approx`, `.ftz`, `ex2`, `rcp` or divide. Each of the four lanes branches over its own erf expansion. 25 registers, no stack, local or shared memory.

### What `torch.compile` emits

The warmed `torch.compile(Model)` (inductor, default mode) emits one Triton kernel `triton_poi_fused_gelu_0` with the same order, `(x*0.5) * (libdevice.erf(x*0.7071067811865476) + 1)`. Autotuning picks `XBLOCK=1024`, `num_warps=4`: 128 threads, 8 elements per thread in two `v4` loads and stores. `libdevice.erf` is CUDA libdevice `__nv_erff`, inlined: per element a branch on `|x|`, a polynomial, and on the large side `ex2.approx.ftz.f32`. See evidence/inductor (output code, best config, PTX).

### Complete original-shape checks

Each run uses one correctness trial of the pinned evaluator. The input is generated on the host with `torch.rand` and copied to the device. No tensor is written to disk.

| Trial | Seed | Input SHA-256 | Exact zeros |
| --- | ---: | --- | ---: |
| 0 | 734796314 | `277685533332404cf21c215b2ee72fd8dba3b2e4df69dfb921719f1afa619943` | 83 |
| 1 | 576165995 | `b257f4e529c554a3d2fb601f8223d73970456181d54956a2d95a053e042aad7d` | 115 |

For both trials:

- Every KDSL output word equals the C trace for all 1,610,612,736 outputs, for every candidate, and again for an active count of 1,610,612,735. Every word meets the derived policy.
- The input bytes, the inactive output bytes and both 4096-byte allocation tails stay unchanged.
- The eager and compiled models pass the evaluator `allclose` against the KDSL output. They differ from it in 53,021,111 (trial 0) and 53,031,035 (trial 1) words, about 3.3%, by at most 5.96e-8. This holds before and after graph capture.
- Captured outputs are poisoned before an independent replay and then checked again.

### Matched measurements

Median CUDA-event times in milliseconds on physical GPU 1 (A100 80GB PCIe). Each operation has 48 randomized, interleaved samples in one resident session. A captured row times one replay of a CUDA graph containing the complete operation. Builds, transfers, checks and compilation are excluded.

Captured (trial 0, trial 1):

| Operation | Trial 0 | Trial 1 |
| --- | ---: | ---: |
| **KDSL vector `3145728x128`** | **7.553** | **7.553** |
| KDSL vector `6291456x64` | 7.555 | 7.555 |
| KDSL vector `1572864x256` | 7.560 | 7.562 |
| KDSL vector `393216x1024` | 7.605 | 7.605 |
| `torch.compile(Model)` | 7.611 | 7.612 |
| Eager `Model` | 7.710 | 7.711 |
| **Speedup over the faster PyTorch (compile)** | **1.0077×** | **1.0079×** |

Selected KDSL sample range: 7.525–7.564 and 7.527–7.567 ms. Compiled range: 7.600–7.626 and 7.597–7.639 ms. The ranges do not overlap. Against eager the speedup is 1.021×.

Uncaptured (CUDA events around one call, which can include host enqueue gaps):

| Operation | Trial 0 | Trial 1 |
| --- | ---: | ---: |
| KDSL vector `3145728x128` | 7.556 | 7.558 |
| `torch.compile(Model)` | 7.700 | 7.697 |
| Eager `Model` | 7.739 | 7.741 |

### Launch sweep

An earlier sweep on trial 0 (32 samples each, all with complete checks) measured these captured medians: vector `3145728x128` 7.561, `6291456x64` 7.563, `1572864x256` 7.569, `786432x512` 7.574, `393216x1024` 7.602, `196608x1024` 7.756, `98304x1024` 7.805; scalar `1572864x1024` 9.424; compile 7.612, eager 7.712. Every vector schedule with one 4-element group per thread runs at the copy speed reported for Sigmoid, Tanh, ELU and Swish at this shape (about 7.56 ms). A `Tensor.copy_` reference took 7.69 ms uncaptured and 8.37 ms captured, so it is no tighter ceiling.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 bench/problems/kernelbench_gelu/preflight.py --output <out>/intake-small
python3 bench/problems/kernelbench_gelu/preflight.py --full --output <out>/intake-full
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_gelu/guarded_checks.py --output <out>/native-guarded
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --launch-timeout 0 \
  python3 bench/problems/kernelbench_gelu/guarded_checks.py --output <out>/native-sanitizer
CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=16 <pytorch-python> \
  bench/problems/kernelbench_gelu/optimizations/experiment.py --trial 0 --output <large-output-directory> \
  --repetitions 24 --rounds 2 --tails --candidate vector:3145728x128 --candidate vector:6291456x64 \
  --candidate vector:1572864x256 --candidate vector:393216x1024
```

The experiment needs about 40 GiB of free device memory and writes no input or output tensor to disk. `--copy-ceiling` adds the `Tensor.copy_` reference. Every native step acquires `/tmp/kcert-gpu.lock`; before measuring, the experiment waits until no other process holds a context on the device.

## Unverified diagnostics

Before the erf capability landed, an unverified hand-written CUDA prototype timed GELU at this shape: the structure with the branch inside erf ran at about 7.60 ms, a branchless form at about 7.78 ms. This motivated the branch in the printed erf expansion. It supports no accepted result.
