# KernelBench FP32 GroupNorm

This study tracks [issue #305](https://github.com/ut-infraai/kcert/issues/305), part of wave 3 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.GroupNorm(num_groups=8, num_channels=64)` to an FP32 `[112, 64, 512, 512]` input: 7 GiB in and 7 GiB out.
The defaults are `eps = 1e-5`, the biased variance and an affine weight and bias, initialized to 1 and 0.
Each of the 896 `(n, group)` slices holds 8 channels × 262,144 = 2,097,152 contiguous elements and is normalized independently.
Each channel is then scaled by its weight and shifted by its bias.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

## Source algorithm

The source reuses the one-pass shifted-data (assumed-mean) algorithm of the [InstanceNorm study](../instance_norm/README.md) ([#288](https://github.com/ut-infraai/kcert/issues/288)).
It is neither Welford's update, which PyTorch's CUDA kernel uses, nor the mean-then-centered two-pass algorithm.
The shift of slice `g` is its first element, `k = x[g, 0]`.

[workload.py](workload.py) generates five ordinary KDSL sources for any tree shape `(batch, channels, groups, rows, columns, lanes, rows2, rows3)`.
The [small fixture](stages) uses the tree `(2, 4, 2, 4, 16, 4, 2, 2)`.
At the original shape, each slice is a row-major `[64, 32768]` block, split into 8192 packets of four adjacent columns.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [moments](stages/moments/source.mlir) | For every packet: a zero-initialized two-carry fold of `d = x - k` and `d * d`, over 64 increasing rows and then four lanes |
| 2 | [combine](stages/combine/source.mlir) | The 8192 partials of each slice, viewed as `[32, 256]`: one two-carry fold per column over increasing rows |
| 3 | [merge](stages/merge/source.mlir) | The 256 values of each slice, viewed as `[16, 16]`: the same column fold |
| 4 | [stats](stages/stats/source.mlir) | One increasing two-carry fold of the 16 values of each slice; `m1 = t1 / D`, `var = max(t2 / D - m1 * m1, +0)`, `mean = k + m1`, `denom = sqrt(var + eps)` |
| 5 | [normalize](stages/normalize/source.mlir) | `y[i] = ((x[i] - mean[g]) / denom[g]) * w[c] + b[c]` with `g = i / 2097152` and `c = (i / 262144) mod 64`, for every active `i` |

Every addition, subtraction, multiplication and division, and the square root, is one nearest-even FP32 operation fixed by the source.
No pass changes any operation order, no multiply-add is contracted and no fast-math flag is used.
`D = 2097152 = 2^21`, so both divisions by `D` are exact unless the result is subnormal.
`eps` is the FP32 value nearest to `1e-5`, as in PyTorch's FP32 kernel.
The clamp is the supported `var <= +0 ? +0 : var` form; NaN passes through it.
The channel index uses the admitted constant `arith.divui` and `arith.remui` rules.

Each difference is one strict FP32 `arith.subf` ([#293](https://github.com/ut-infraai/kcert/issues/293), [subtraction guide](../../../../../docs/FP32_SUBTRACT_GUIDE.md)), emitted as `sub.rn.f32`.

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these five exact sessions.
The shared caller has these arguments:

- the twelve allocations `x`, `w`, `b`, `s1`, `s2`, `t1`, `t2`, `r1`, `r2`, `mean`, `denom` and `y`;
- `slices` for stages 1 to 4;
- `count` for stage 5.

The operator passes `slices = 896`, `count = slices * 2097152`, and the model's actual `weight` and `bias` tensors.
Readable views are fully initialized, every output is separated from every other view, and the stage-1 `x` view is 16-byte aligned.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Why this algorithm and tree

The operator is memory-bound, and warmed `torch.compile` takes about 13.8 ms, about three passes over the tensor.
As in the InstanceNorm study, a KDSL stage cannot keep a slice on chip between stages, so each full-tensor stage reads `x` from DRAM.
A two-pass source needs four full passes; shifted moments need three.
The naive one-pass formula `E[x²] - E[x]²` is the source that failed for LayerNorm (#239): it cancels catastrophically when `|μ| ≫ σ`.
Shifting by a sample of the slice removes the dependence on `|μ|/σ`.
For a constant slice, such as the #239 counterexample value `1.000100016593933`, every `d` is exactly zero.
So `mean = k` exactly, and every normalized value is exactly `+0`.

A GroupNorm slice is eight times an InstanceNorm plane.
Keeping the 256-element stage-1 packets and the InstanceNorm combine width would give `L = 255 + 31 + 255 = 541` rounded additions on a leaf-to-root path.
The source bound below then fails the criterion for `|y|` above about 0.4.
The extra `merge` stage keeps `L = 255 + 31 + 15 + 15 = 316`, one less than the InstanceNorm tree, for about 0.01 ms per call.

## Numerical boundary

KDSL proves each stage exact against its own source.
The relation between the source and the exact GroupNorm is the first-order error analysis of the InstanceNorm study, plus the two affine roundings.
The analysis assumes no overflow or underflow; the higher-order terms are below 1e-9.

Notation:

- `u = 2^-24` and `γ_L = Lu/(1 - Lu)`;
- `L = 316`, the rounded additions on every leaf-to-root path of the tree;
- `μ` and `σ²` are the slice's exact mean and biased variance, and `S = sqrt(σ² + eps)`;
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
`κ` depends on the data, so the experiment checks a per-slice premise.
It computes `κ`, `|μ|/S` and the largest exact `|y|` of every slice in FP64.
For each of the eight channels of the slice, bound minus criterion `atol + rtol·|w y + b|` is piecewise affine in `y`, with kinks only at `0` and `-b/w`.
So the experiment requires the bound to stay within the criterion at `-max|y|`, `0`, `max|y|` and `-b/w` when it lies inside.
On both original-shape seeds the premise holds for every channel of all 896 slices: `κ ≤ 2.993`, `|y| ≤ 1.736`, and the largest bound/criterion ratio is 0.865.
For upstream `torch.rand` inputs `κ` is at most about 3, and with the default affine the bound stays within the criterion while `|y| ≤ 4.2`.

The bound is not uniform.
If a slice's first element is a far outlier, `κ` grows like `(x[g,0] - μ)²/S²` and the bound no longer guarantees the criterion.
The `outlier_shift` small family exercises that case for exactness only.
A uniform bound would need a Welford/Chan combine, which costs one division per element; see the coordination note on [#239](https://github.com/ut-infraai/kcert/issues/239#issuecomment-6380541753).
Agreement with PyTorch's own Welford result remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
PyTorch also folds the affine into `x * (w / S) + (b - μ w / S)`; the source keeps the separate division, product and sum.
Measured against FP64, the largest mean error is 3.2e-7 S and the largest denominator relative error is 7.0e-7.
The largest output difference from actual eager PyTorch is 1.55e-6.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover three trees and 13 input families:

- the trees `(2,4,2,4,16,4,2,2)` and `(2,6,3,8,32,4,4,2)` run every family at active slices zero, one and all, and with a partial final slice for stage 5;
- the families are the upstream distribution, a general affine with signed-zero weights and biases, mixed signs, constant slices (the #239 value), a large offset, an outlier shift, a variance near `eps`, signed zeros, subnormals, mixed magnitudes, overflow, infinities and NaNs;
- the tree `(1,2,1,2,2048,4,32,16)` keeps the original 32-row combine and 16-row merge folds, with their unroll and narrowing, and runs every family at zero and one active slice (`--label=-mid`).

The modeled checker's cost grows faster than linearly with the caller size.
A tree with the original 8192 packets needs a 32768-element slice, and one modeled caller of it did not finish in over an hour, so it was stopped.
The original packet count and launch shapes are checked natively at the original shape instead, over every byte.

They compare every byte of the candidate pipeline with the ordered original sources and with the independent NumPy [oracle](workload.py).
They also replay every stage and the pipeline in fresh processes.

```sh
python3 bench/problems/kernelbench_group_norm/run.py --output outputs/group-norm-305/model \
  --shapes 2x4x2x4x16x4x2x2,2x6x3x8x32x4x4x2 --label=-narrow
python3 bench/problems/kernelbench_group_norm/run.py --output outputs/group-norm-305/model \
  --shapes 1x2x1x2x2048x4x32x16 --label=-mid
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_group_norm/run.py --native \
  --output outputs/group-norm-305/native --shapes 2x4x2x4x16x4x2x2,2x6x3x8x32x4x4x2 --label=-narrow
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_group_norm/run.py --native --smoke \
  --output outputs/group-norm-305/sanitized
```

The original-shape runner generates seeded `torch.rand` inputs on the device, so no tensor is written to disk.
It holds `/tmp/kcert-gpu.lock` for every native phase and uses physical GPU 1.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_group_norm/experiment.py --output outputs/group-norm-305/full \
  --plans u4 --label confirmed-seed20261024 --seed 20261024 --repetitions 40 --rounds 2 --stage-times
```

The runner constructs each registered plan from the unchanged sources and saves the stage emissions and replay records.
It reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
It copies the pinned model's `weight` and `bias` into the `w` and `b` allocations.
It then checks the following, before and after timing:

- every output element, bitwise against the exact-trace device oracle;
- every word of the eight workspace buffers;
- every input element, regenerated from the seed, and every weight and bias word;
- 256-byte guards before and after every allocation.

The device oracle evaluates the source trace with explicit elementwise PyTorch operations.
NumPy reproduces it bitwise on four sampled complete slices.
The runner also applies the pinned criterion against the actual eager Model.
Inactive-output checks run 77 and 0 active slices, and a final slice with 37 inactive elements.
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

- KDV revision: `origin/main` at `d9d03fc9`, which includes strict `arith.subf` (#315) and the InstanceNorm study (#302). KernelBench revision `423217d9`, level 1 problem 35.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the confirmed runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.
- Pipeline identity SHA-256 `0913fb666759ffc436632d261f1d737e280a556aa915826e636994f57d9a456b`.

### Selected registered schedule

Plan `u4` applies only registered passes to the unchanged sources:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| moments | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [896, 256, 32]` static | 28672 × 256 | 32 | 4.325 |
| combine | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [896, 256, 1]` static | 896 × 256 | 80 | 0.066 |
| merge | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [896, 16, 1]` static | 896 × 16 | 43 | 0.008 |
| stats | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [896, 32]` | 896 × 32 | 49 | 0.007 |
| normalize | `loop.parallelize [458752, 1024]`, `loop.vectorize 4` | 458752 × 1024 | 27 | 8.836 |

No stage uses spills, local memory or shared memory.

- **Moments.** Four `LDG.E.128` loads per unrolled row-loop iteration; `sub.rn`, `add.rn` and `mul.rn` only. It reads 7 GiB at about 1.74 TB/s.
- **Stats.** Emits `sqrt.rn.f32`.
- **Normalize.** One `LDG.E.128`, four `div.rn.f32`, four separate `mul.rn.f32` and `add.rn.f32` for the affine, and one `STG.E.128` per packet, with the original alignment fallback and scalar tail. It moves 14 GiB at about 1.70 TB/s.

The selected emissions, replay records, build receipts and SASS are in evidence/selected.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **13.221888** ± 0.0070 | 18.455552 | 13.802496 ± 0.0188 | **1.0439×** |
| 20261024 | device events | 13.245440 ± 0.1126 | 18.783232 | 14.003712 ± 0.1656 | 1.0572× |
| 20261024 | synchronized host | 13.251797 | 18.827389 | 13.996422 | 1.0562× |
| 20261025 | queued device events | **13.222912** ± 0.0074 | 18.465792 | 13.808128 ± 0.0192 | **1.0443×** |
| 20261025 | device events | 13.248512 ± 0.1149 | 18.813951 | 14.003200 ± 0.2040 | 1.0570× |
| 20261025 | synchronized host | 13.253996 | 18.862203 | 14.006149 | 1.0568× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 4.4% over warmed `torch.compile`.
In that scope the slowest KDSL sample (13.235 and 13.236 ms) is faster than the fastest `torch.compile` sample (13.761 and 13.763 ms) on both seeds.
The same holds in the device-event scope (13.770 and 13.782 ms against 13.921 and 13.929 ms).
The screening run of the same plan on seed 20261024 measured 1.0439× queued.
Before `arith.subf` reached main, the same tree and plan with each difference spelled `a + b * -1` measured 1.0440× and 1.0441× on the same seeds.
Eager PyTorch is 1.40× slower than KDSL.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, all 1,879,048,192 outputs and every word of `s1`, `s2`, `t1`, `t2`, `r1`, `r2`, `mean` and `denom` match the exact-trace oracle bitwise, before and after timing. Every output meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch; the largest absolute differences are 1.43e-6 and 1.55e-6. |
| Oracle cross-check | NumPy reproduces the device oracle bitwise on complete slices 0, 1, 448 and 895, at every stage and for the output. |
| Inputs, guards and inactive bytes | All 7,516,192,768 input bytes are regenerated and compared, and the weight and bias words are compared, after each validated launch. Every 256-byte guard is unchanged. With 77 and 0 active slices, every inactive workspace and output byte keeps its poison pattern. With all slices and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Source-bound premise | Holds on every channel of every slice of both seeds; the largest bound/criterion ratios are 0.864 and 0.865. |
| Small complete callers | Modeled: 80 complete pipeline callers over the trees `(2,4,2,4,16,4,2,2)` and `(2,6,3,8,32,4,4,2)` and all 13 families. In each one the candidate equals the ordered original sources over every byte, and the original sources match the NumPy oracle exactly, except that 6623 NaN cells compare by class. Mid tree `(1,2,1,2,2048,4,32,16)`: 27 more callers (every family at zero and one active slice, and a partial final slice), with the same result; 13350 NaN cells compare by class. Native: the same 80 callers on GPU 1 with 64-byte external guards, compared with both the modeled sources and the oracle. Ten of them also run the normalize stage alone at pointer residues 0, 4 and 12. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 7 instrumented pipeline callers (35 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for small and original-shape sources. |

### Schedule search and losing trials

All screens use complete validation and 12 interleaved samples per operation; values are queued medians in ms.

| Plan | Change from `u4` | Operator | Moments | Normalize | Record |
| --- | --- | ---: | ---: | ---: | --- |
| `u4` | selected | 13.217 | 4.326 | 8.838 | screen |
| `u8`, `u16` | stage-1 unroll | 13.219, 13.217 | 4.323, 4.321 | 8.834, 8.838 | screen |
| tree `[32, 65536]`, 8 lanes | two 16-byte loads per row, same `L = 316` | 13.270 | 4.375 | 8.835 | record |

The unroll factors differ by at most 0.002 ms, within the sample spread; `u4` is the same plan the InstanceNorm study selected.
The InstanceNorm screens already showed that other stage-1 blocks, plane groupings and normalize block sizes lose; the GroupNorm stages share those launch shapes.
No hand-edited prototype was needed, and no capability issue was required.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the five stages over complete caller memory. The host enqueues the five verified launches in order on one stream.
- The relation to the exact GroupNorm is the first-order source bound above, under a per-slice premise that the runner checks in FP64. No universal equivalence to PyTorch's Welford reduction or its fused affine is claimed.
- The weight and bias are caller inputs. The measured operator uses the pinned initialization (1 and 0); the small `affine` family checks other values and signed zeros for exactness only.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises. The pinned LLVM backend performs the 16-byte load combination.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 7 GiB original-shape run.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.
