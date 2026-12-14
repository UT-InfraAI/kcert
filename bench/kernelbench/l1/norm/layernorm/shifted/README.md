# KernelBench FP32 LayerNorm: shifted-moments pipeline

This study tracks [issue #239](https://github.com/ut-infraai/kcert/issues/239), part of [campaign #234](https://github.com/ut-infraai/kcert/issues/234).
The pinned upstream model applies `nn.LayerNorm((64, 256, 256))` to an FP32 `[16, 64, 256, 256]` input: 256 MiB in and 256 MiB out.
Each of the 16 samples is normalized over all of its `D = 4,194,304 = 2^22` elements, not just the last dimension.
The defaults are `eps = 1e-5`, the biased variance and an elementwise affine weight and bias of `D` entries each, initialized to 1 and 0.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`, together with this source's numerical contract.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.
The package's [intake, baseline and centered-source history](../README.md) is unchanged.

## Source algorithm

The source reuses the one-pass shifted-data (assumed-mean) algorithm of the [InstanceNorm](../../instance_norm/README.md) (#288) and [GroupNorm](../../group_norm/README.md) (#305) studies.
It is neither Welford's update, which PyTorch's CUDA kernel uses, nor the mean-then-centered two-pass algorithm of the earlier #329 checkpoint.
The shift of sample `s` is its first element, `k = x[s, 0]`.

[workload.py](workload.py) generates five ordinary KDSL sources for any tree `(batch, rows, columns, lanes, rows2, rows3)`.
The [small fixture](stages) uses the tree `(2, 4, 16, 4, 2, 2)`.
At the original shape the tree is `(16, 32, 131072, 4, 16, 32)`: each sample is a row-major `[32, 131072]` block, split into 32768 packets of four adjacent columns.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [moments](stages/moments/source.mlir) | For every packet: a zero-initialized two-carry fold of `d = x - k` and `d * d`, over 32 increasing rows and then four lanes |
| 2 | [combine](stages/combine/source.mlir) | The 32768 partials of each sample, viewed as `[16, 2048]`: one two-carry fold per column over increasing rows |
| 3 | [merge](stages/merge/source.mlir) | The 2048 values of each sample, viewed as `[32, 64]`: the same column fold |
| 4 | [stats](stages/stats/source.mlir) | One increasing two-carry fold of the 64 values of each sample; `m1 = t1 / D`, `var = max(t2 / D - m1 * m1, +0)`, `mean = k + m1`, `denom = sqrt(var + eps)` |
| 5 | [normalize](stages/normalize/source.mlir) | `y[i] = ((x[i] - mean[s]) / denom[s]) * w[j] + b[j]` with `s = i / D` and `j = i mod D`, for every active `i` |

Every addition, subtraction, multiplication and division, and the square root, is one nearest-even FP32 operation fixed by the source.
No pass changes any operation order, no multiply-add is contracted and no fast-math flag is used.
`D = 2^22`, so both divisions by `D` are exact unless the result is subnormal.
`eps` is the FP32 value nearest to `1e-5`, as in PyTorch's FP32 kernel.
The clamp is the supported `var <= +0 ? +0 : var` form; NaN passes through it.
The sample and element indices use the admitted constant `arith.divui` and `arith.remui` rules.
Each difference is one strict FP32 `arith.subf` (#293).

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these five exact sessions.
The shared caller has these arguments:

- the twelve allocations `x`, `w`, `b`, `s1`, `s2`, `t1`, `t2`, `r1`, `r2`, `mean`, `denom` and `y`;
- `slices` for stages 1 to 4;
- `count` for stage 5.

The operator passes `slices = 16` and `count = 16 · 2^22`, with the model's actual `weight` and `bias` tensors flattened to `D` words.
Readable views are fully initialized, every output is separated from every other view, and the stage-1 `x` view is 16-byte aligned.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Why this algorithm, tree and launch

The operator is memory-bound.
Warmed `torch.compile` takes about 0.82 ms in the queued scope.
A KDSL stage cannot keep a sample on chip between stages, so each full-tensor stage reads `x` from DRAM.
Shifted moments need one statistics pass and one normalize pass.
The centered two-pass source needs an extra full read, and its registered #329 schedule measured 1.156–1.162 ms.
The naive one-pass formula `E[x²] - E[x]²` cancels catastrophically when `|μ| ≫ σ`; it is the source that failed the #239 constant-input diagnostic.
Shifting by a sample element removes the dependence on `|μ|/σ`.
For a constant sample, such as the #239 counterexample value `1.000100016593933`, every `d` is exactly zero.
Then `mean = k` exactly, and every normalized value is exactly `+0`.

A LayerNorm sample is twice a GroupNorm slice.
The tree keeps the leaf-to-root path at `L = 127 + 15 + 31 + 63 = 236` rounded additions, 80 fewer than GroupNorm's 316.
Stage-1 packets of 128 elements give 524,288 owner threads.
The combine width of 16 keeps 32,768 independent fold owners in flight.
In the screens below, a 64-row combine with only 8192 owners took 31 µs against 10 µs.

The affine parameters have one entry per element, 32 MiB together, and every sample reuses them.
With one packet per thread, the normalize grid sweeps the tensor sample after sample.
Each `w[j]` and `b[j]` is then evicted before the next sample needs it, so DRAM serves gamma and beta 16 times.
The selected launch instead sets the grid stride to exactly one sample: `grid · block · 4 = D`, with 1024 × 1024 threads.
Each thread visits the same `j` in all 16 samples, so a block re-reads the same 32 KiB of parameters 16 times in a row, from cache.
This one launch parameter takes the normalize stage from 0.654 ms to 0.354 ms.
Gamma and beta, indexed by `i mod D`, now move as guarded 16-byte packets like `x`, because `D` is a multiple of four (`loop.vectorize` [modular-consecutive views](../../../../../../src/forms/loop_vectorize/README.md#modular-consecutive-readonly-views)).
The A100 measurements above predate this. They were taken with four scalar lanes each, which cost instructions but not DRAM traffic.

## Numerical boundary

KDSL proves each stage exact against its own source.
The relation between the source and the exact LayerNorm is the first-order error analysis of the GroupNorm study, with `L = 236`.
The analysis assumes no overflow or underflow; the higher-order terms are below 1e-9.

Notation:

- `u = 2^-24` and `γ_L = Lu/(1 - Lu)`;
- `μ` and `σ²` are the sample's exact mean and biased variance, and `S = sqrt(σ² + eps)`;
- `κ = (μ - k)² / S²` is the shift condition;
- `y = (x - μ)/S` is the exact normalized value, and `z = w y + b` the exact output.

Bounds, step by step:

1. **Partial sums.**
   - `|t1/D - (μ - k)| ≤ γ_{L+1} E|x - k|`.
   - All terms of the second fold are nonnegative, so `t2/D = E(x - k)² (1 + φ)` with `|φ| ≤ γ_{L+3}`.
2. **Variance.** `E|x - k| ≤ sqrt(E(x - k)²)`, and `E(x - k)² = σ² + (μ - k)² ≤ S²(1 + κ)`. Therefore:
   - the computed variance differs from `σ²` by at most about `(3γ_{L+3} + 2u) S²(1 + κ)`;
   - the clamp cannot increase that error.
3. **Denominator.** It has relative error at most `1.5 γ_{L+4} (1 + κ) + 1.5u`.
4. **Mean.** It has absolute error at most `γ_{L+1} sqrt(1 + κ) S + u|μ|`.
5. **Normalized value.** The subtraction and division add two roundings:

   `E_n = |n' - y| ≤ γ_{L+1} sqrt(1 + κ) + u|μ|/S + |y| (1.5 γ_{L+4} (1 + κ) + 3.5u)`
6. **Affine output.** The product and the sum add two roundings:

   `|z' - z| ≤ |w| E_n + u|w y| + u|w y + b|`

[workload.output_bound](workload.py) evaluates this bound.
`κ` depends on the data, so the experiment checks the premise in FP64 on the device, at every element.
For each element it evaluates the bound at the element's exact `y` and its own `w[j]`, `b[j]`, and requires the bound to stay below `atol + rtol·|w y + b|`.
On both original-shape seeds the premise holds at all 67,108,864 elements: `κ ≤ 2.986`, `|y| ≤ 1.734`, and the largest bound/criterion ratio is 0.648.
For upstream `torch.rand` inputs `κ` is at most about 3 and `|μ|/S` about 1.74; with the default affine the bound then stays within the criterion for every `|y|`, with ratio at most 0.862.

The bound is not uniform.
If a sample's first element is a far outlier, `κ` grows like `(x[s,0] - μ)²/S²` and the bound no longer guarantees the criterion.
The `outlier_shift` small family exercises that case for exactness only.
Large offsets with tiny spread also make `u|μ|/S` large, and then the bound says nothing.
The #239 finite pattern `[100000, 100000.0078125, 99999.9921875, 100000.015625]`, repeated, is such a case (`u|μ|/S ≈ 0.64`).
There, rounding the mean to FP32 decides the result:

| Implementation | First four outputs |
| --- | --- |
| this source (NumPy exact trace, one full sample) | `[0, 0.8410075, -0.8410075, 1.682015]` |
| actual eager Model | `[0, 0.77525437, -0.77525437, 1.55050874]` |
| actual `torch.compile` Model | `[-0.83153331, 0, -1.66306663, 0.83153331]` |
| exact arithmetic (mean `100000.00390625`) | `[-0.4205, 0.4205, -1.2615, 1.2615]` |

The two PyTorch references already disagree beyond the criterion ([#239 comment](https://github.com/ut-infraai/kcert/issues/239#issuecomment-6382035429)).
This source does not meet the criterion against eager on that pattern either.
The `ulp_offset` small family checks it for exactness only.
No caller domain is narrowed and no tolerance is changed: the claim is the source-bound premise, checked on the measured inputs, as in the InstanceNorm, GroupNorm and BatchNorm studies.
A uniform bound would need a Welford/Chan combine, costing one division per element.
Agreement with PyTorch's own Welford result remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
PyTorch also folds the affine into a fused scale and shift; the source keeps the separate division, product and sum.
Measured against FP64, the largest mean error is 2.4e-7 S and the largest denominator relative error is 3.9e-7.
The largest output difference from actual eager PyTorch is 3.46e-6.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover three trees and 14 input families:

- the trees `(2,4,16,4,2,2)` and `(3,8,32,4,4,2)` run every family at active samples zero, one and all, and with a partial final sample for stage 5;
- the families are:
  - the upstream distribution, and a general per-element affine with signed-zero weights and biases;
  - mixed signs, constant samples (the #239 value), the #239 `ulp_offset` pattern, a large offset, an outlier shift and a variance near `eps`;
  - signed zeros, subnormals, mixed magnitudes, overflow, infinities and NaNs;
- the tree `(1,2,2048,4,16,32)` keeps the original 16-row combine and 32-row merge folds, with their unroll and narrowing, and runs every family at zero and one active sample (`--label=-mid`).

They compare every byte of the candidate pipeline with the ordered original sources and with the independent NumPy [oracle](workload.py).
They also replay every stage and the pipeline in fresh processes.

```sh
python3 bench/problems/kernelbench_layernorm/shifted/run.py --plan u4 --output outputs/layernorm-239/model \
  --shapes 2x4x16x4x2x2,3x8x32x4x4x2 --label=-narrow
python3 bench/problems/kernelbench_layernorm/shifted/run.py --plan u4 --output outputs/layernorm-239/model \
  --shapes 1x2x2048x4x16x32 --label=-mid
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_layernorm/shifted/run.py --plan u4 --native \
  --output outputs/layernorm-239/native --shapes 2x4x16x4x2x2,3x8x32x4x4x2 --label=-narrow
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_layernorm/shifted/run.py --plan u4 --native --smoke \
  --output outputs/layernorm-239/sanitized
```

The original-shape runner generates the seeded `torch.rand` input on the device, so no tensor is written to disk.
It holds `/tmp/kcert-gpu.lock` for every native phase and uses physical GPU 1.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_layernorm/shifted/experiment.py --output outputs/layernorm-239/full \
  --plans u4 --label confirmed-seed20261024 --seed 20261024 --repetitions 40 --rounds 2 --stage-times
```

The runner constructs each registered plan from the unchanged sources and saves the stage emissions and replay records.
It reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
It copies the pinned model's `weight` and `bias` into the `w` and `b` allocations.
It then checks the following, before and after timing:

- every output element, bitwise against the exact-trace device oracle;
- every word of the eight workspace buffers;
- every input element, regenerated from the seed, and every weight and bias word;
- 4096-byte guards before and after every allocation.

The device oracle evaluates the source trace with explicit elementwise PyTorch operations.
NumPy reproduces it bitwise on four sampled complete samples.
The runner also applies the pinned criterion against the actual eager Model.
Inactive-output checks run 7 and 0 active samples, and a final sample with 37 inactive elements.
Eager PyTorch, warmed `torch.compile(fullgraph=True)` and each KDSL pipeline are timed in randomized interleaved order.
Each sample is one complete operator call on the PyTorch current stream, in two scopes:

- device events;
- queued device events, recorded after a device busy-wait so that host dispatch is excluded.

Synchronized host latency is reported separately.
`--stage-times` also times each stage launch alone.
compact.py replaces encoded candidate bytes in run records with their digests before retention.

## Result

Status: the optimization target is met.
The registered pipeline wins repeatably on GPU 1 at the original shape over the faster PyTorch baseline, warmed `torch.compile`.
No compiler, proof or shared-layer file changed.

- KDV revision: `origin/main` at `af174825`. KernelBench revision `423217d9`, level 1 problem 40.
- Compiler executable SHA-256 `bc3247e3…72df0`, build identity `970f84c8…5332c`.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`. No other compute process used GPU 1 during the measured runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.
- Pipeline identity SHA-256 `024fedd5758af3b42c8dd59aefc517115800b200a1140d63ec656de734ce9732`, identical in all three runs.

### Selected registered schedule

Plan `u4` applies only registered passes to the unchanged sources:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| moments | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [16, 256, 128]` static | 2048 × 256 | 32 | 0.168 |
| combine | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [16, 256, 8]` static | 128 × 256 | 32 | 0.010 |
| merge | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [16, 64, 1]` static | 16 × 64 | 80 | 0.017 |
| stats | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [16, 32]` | 16 × 32 | 54 | 0.007 |
| normalize | `loop.parallelize [1024, 1024]`, `loop.vectorize 4` | 1024 × 1024 | 42 | 0.355 |

No stage uses spills, local memory or shared memory.

- **Moments.** Four `LDG.E.128` loads per unrolled row-loop iteration; `sub.rn`, `add.rn` and `mul.rn` only. It reads 256 MiB at about 1.60 TB/s.
- **Stats.** Emits `sqrt.rn.f32`.
- **Normalize.** One `LDG.E.128` for `x`, scalar lane loads for the statistics and the affine parameters, four `div.rn.f32`, four separate `mul.rn.f32` and `add.rn.f32`, and one `STG.E.128` per packet. The original alignment fallback and scalar tail are kept. With gamma and beta served from cache, it moves about 544 MiB of DRAM traffic at about 1.61 TB/s.

The selected emissions, replay records, build receipts and SASS are in evidence/selected.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).

| Run | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| seed 20261024 | queued device events | **0.556032** ± 0.0058 | 9.870336 | 0.822272 | **1.4788×** |
| seed 20261024 | device events | 0.580608 | 9.931264 | 1.074176 | 1.8501× |
| seed 20261024 | synchronized host | 0.587742 | 10.757278 | 1.137409 | 1.9352× |
| seed 20261025 | queued device events | **0.555008** ± 0.0054 | 9.868800 | 0.823296 | **1.4834×** |
| seed 20261025 | device events | 0.579072 | 9.935360 | 1.050112 | 1.8134× |
| seed 20261025 | synchronized host | 0.585652 | 10.831381 | 1.067066 | 1.8220× |
| independent, seed 20261024 | queued device events | **0.555008** | 9.872384 | 0.822272 ± 0.0013 | **1.4815×** |
| independent, seed 20261024 | device events | 0.585728 ± 0.0081 | 9.928704 | 0.997376 | 1.7028× |
| independent, seed 20261024 | synchronized host | 0.599414 | 10.401808 | 1.008580 | 1.6826× |

Values are medians; ± gives the standard deviation where no single outlier dominates it.
The queued scope gives the conservative margin, about 48% over warmed `torch.compile`.
In that scope the slowest KDSL sample of both confirmed seeds (0.586 and 0.583 ms) is faster than the fastest `torch.compile` sample (0.814 and 0.815 ms).
The independent run, a fresh construction, replay and build, repeats the medians to within 0.001 ms.
In it, one queued KDSL sample of 2.178 ms is an isolated outlier; the other 79 are at most 0.565 ms, below the fastest `torch.compile` sample (0.819 ms).
Isolated multi-millisecond samples also appear for both PyTorch baselines.
In the device-event scope, `torch.compile`'s host dispatch is not hidden, and the speedup rises to 1.70–1.85×.
Eager PyTorch is 17.8× slower than KDSL.
Seed 20261024, seed 20261025 and the independent run retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | In all three runs, all 67,108,864 outputs and every word of `s1`, `s2`, `t1`, `t2`, `r1`, `r2`, `mean` and `denom` match the exact-trace oracle bitwise, before and after timing. Every output meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch; the largest absolute difference is 3.46e-6. The actual compiled Model also passes against eager. |
| Oracle cross-check | NumPy reproduces the device oracle bitwise on complete samples 0, 1, 8 and 15, at every stage and for the output. |
| Inputs, guards and inactive bytes | All 268,435,456 input bytes are regenerated and compared, and every weight and bias word is compared, after each validated launch. Every 4096-byte guard is unchanged. With 7 and 0 active samples, every inactive workspace and output byte keeps its poison pattern. With all samples and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Source-bound premise | Holds at every element of both seeds; the largest bound/criterion ratios are 0.648 and 0.622. |
| Small complete callers | Modeled: 86 complete pipeline callers over the trees `(2,4,16,4,2,2)` and `(3,8,32,4,4,2)` and all 14 families. In each one the candidate equals the ordered original sources over every byte, and the original sources match the NumPy oracle exactly, except that 3806 NaN cells compare by class. Mid tree `(1,2,2048,4,16,32)`: 29 more callers (every family at zero and one active sample, and a partial final sample), with the same result; 13382 NaN cells compare by class. Native: the same 86 callers on GPU 1 with 64-byte external guards, compared with both the modeled sources and the oracle. Ten of them also run the normalize stage alone at pointer residues 0, 4 and 12. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 7 instrumented pipeline callers (35 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for small and original-shape sources. |

### Schedule search and losing trials

All screens use complete validation and 12 interleaved samples per operation per round, 2 rounds; values are queued medians in ms on seed 20261024.

| Tree / plan | Change from selected | `L` | Operator | Moments | Combine | Merge | Normalize | Record |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: | --- |
| `(…,4,16,32)` `u4` | selected | 236 | 0.556 | 0.167 | 0.010 | 0.017 | 0.354 | screen |
| `(…,4,64,32)` `u4` | 64-row combine, 16-value stats | 236 | 0.577 | 0.166 | 0.031 | 0.016 | 0.354 | screen |
| `(…,4,64,32)` `u4-n16384x1024` | one packet per normalize thread | 236 | 0.860 | 0.165 | 0.032 | 0.016 | 0.654 | same |
| `(…,4,64,32)` `u4-n2048x512`, `-n4096x256`, `-n512x1024` | normalize blocks of 512 and 256, or a half-sample stride | 236 | 0.576, 0.562, 0.588 | 0.167 | 0.030–0.032 | 0.016 | 0.355, 0.358, 0.369 | screen |
| `(…,4,64,32)` `u8` | stage-1 unroll 8 | 236 | 0.580 | 0.168 | 0.032 | 0.016 | 0.355 | same |
| `(…,4,8,64)` `u4` | 8-row combine, 64-row merge | 260 | 0.562 | 0.168 | 0.009 | 0.029 | 0.353 | screen |
| `(16,16,262144,4,16,64)` `u4` | 64-element stage-1 packets | 204 | 0.568 | 0.172 | 0.013 | 0.029 | 0.354 | screen |

`(…,…)` abbreviates the tree `(16, 32, 131072, …)`.
The one-packet-per-thread normalize, the GroupNorm default, re-reads gamma and beta from DRAM for every sample and loses to `torch.compile`.
Normalize block sizes and stage-1 unroll differ by less than the sample spread.
No hand-edited prototype was needed, and no capability issue was required.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the five stages over complete caller memory. The host enqueues the five verified launches in order on one stream.
- The relation to the exact LayerNorm is the first-order source bound above, under a per-element premise that the runner checks in FP64. No universal equivalence to PyTorch's Welford reduction or its fused affine is claimed. The #239 `ulp_offset` edge, on which eager and compiled PyTorch already disagree, lies outside the premise, and this source does not match eager there.
- The weight and bias are caller inputs. The measured operator uses the pinned initialization (1 and 0); the small `affine` family checks other per-element values and signed zeros for exactness only.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises. The pinned LLVM backend performs the 16-byte load combination in stage 1.
- The cache reuse of gamma and beta is a measured performance property of the launch, not a proved one; correctness does not depend on it.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the original-shape run.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.
