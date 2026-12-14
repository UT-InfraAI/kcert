# KernelBench FP32 InstanceNorm2d

This study tracks [issue #288](https://github.com/ut-infraai/kcert/issues/288), part of round 4 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.InstanceNorm2d(64)` to an FP32 `[112, 64, 512, 512]` input: 7 GiB in and 7 GiB out.
The defaults are `affine=False`, `track_running_stats=False`, `eps = 1e-5` and the biased variance.
Each of the 7168 `(n, c)` planes holds 262,144 contiguous elements and is normalized independently.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

## Source algorithm

The source uses the one-pass shifted-data (assumed-mean) algorithm.
It is neither Welford's update, which PyTorch's CUDA kernel uses, nor the mean-then-centered two-pass algorithm.
The shift of plane `p` is its first element, `k = x[p, 0]`.

[workload.py](workload.py) generates four ordinary KDSL sources for any tree shape.
The [small fixture](stages) uses the tree `(3, 4, 8, 4, 2)`.
At the original shape, each plane is a row-major `[64, 4096]` block, split into 1024 packets of four adjacent columns.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [moments](stages/moments/source.mlir) | For every packet: a zero-initialized two-carry fold of `d = x - k` and `d * d`, over 64 increasing rows and then four lanes |
| 2 | [combine](stages/combine/source.mlir) | The 1024 partials of each plane, viewed as `[32, 32]`: one two-carry fold per column over increasing rows |
| 3 | [stats](stages/stats/source.mlir) | One increasing two-carry fold of the 32 values of each plane; `m1 = t1 / D`, `var = max(t2 / D - m1 * m1, +0)`, `mean = k + m1`, `denom = sqrt(var + eps)` |
| 4 | [normalize](stages/normalize/source.mlir) | `y[i] = (x[i] - mean[p]) / denom[p]` with `p = i / 262144`, for every active `i` |

Every addition, multiplication and division, and the square root, is one nearest-even FP32 operation fixed by the source.
No pass changes any operation order, and no fast-math flag is used.
`D = 262144 = 2^18`, so both divisions by `D` are exact unless the result is subnormal.
`eps` is the FP32 value nearest to `1e-5`, as in PyTorch's FP32 kernel.
The clamp is the supported `var <= +0 ? +0 : var` form; NaN passes through it.

Public intake refuses `arith.subf` ([#293](https://github.com/ut-infraai/kcert/issues/293)), so every `a - b` is spelled `a + b * -1`, as in the [MSE study](../../pool_reduce/mse_loss/README.md).
Multiplication by -1 is an exact negation, so each spelled difference is bitwise the rounded difference for every non-NaN result.
LLVM folds each negation into `sub.rn.f32`.

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these four exact sessions, as in the [L1Norm study](../l1norm/README.md).
The shared caller has these arguments:

- the eight allocations `x`, `s1`, `s2`, `t1`, `t2`, `mean`, `denom` and `y`;
- `planes` for stages 1 to 3;
- `count` for stage 4.

The operator passes `planes = 7168` and `count = planes * 262144`.
Readable views are fully initialized, every output is separated from every other view, and the stage-1 `x` view is 16-byte aligned.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Why this algorithm

The operator is memory-bound.
Warmed `torch.compile` emits one Triton kernel that takes 14.07 ms, about three passes over the tensor.
A KDSL stage cannot keep a plane on chip between stages, so each full-tensor stage reads `x` from DRAM.

- **Two-pass algorithm.** Mean, then centered variance, then normalize takes four full passes, about 4.3 + 4.3 + 8.8 = 17.4 ms. That is slower than `torch.compile`.
- **Plane chunks for L2 reuse.** Enqueuing the stages chunk by chunk did not recover the extra pass. A CUDA probe, used only for this design decision, was slower than the unchunked launches at every chunk size from 4 to 64 planes. The per-launch tails cost more than the L2 hits saved.
- **Shifted moments.** Both moments come from the same pass, so the operator needs three passes in total.

The naive one-pass formula `E[x²] - E[x]²` is the source that failed for LayerNorm (#239): it cancels catastrophically when `|μ| ≫ σ`.
Shifting by a sample of the plane removes the dependence on `|μ|/σ`.
For a constant plane, such as the #239 counterexample value `1.000100016593933`, every `d` is exactly zero.
So `mean = k` exactly, and every output is exactly `+0`.

## Numerical boundary

KDSL proves each stage exact against its own source.
The relation between the source and the exact InstanceNorm is the following source-bound first-order error analysis.
The analysis assumes no overflow or underflow; the higher-order terms are below 1e-9.

Notation:

- `u = 2^-24` and `γ_L = Lu/(1 - Lu)`;
- `L = 255 + 31 + 31 = 317`, the rounded additions on every leaf-to-root path of the tree;
- `μ` and `σ²` are the plane's exact mean and biased variance, and `S = sqrt(σ² + eps)`;
- `κ = (μ - k)² / S²` is the shift condition.

Bounds, step by step:

1. **Partial sums.**
   - `|t1/D - (μ - k)| ≤ γ_{L+1} E|x - k|`.
   - All terms of the second fold are nonnegative, so `t2/D = E(x - k)² (1 + φ)` with `|φ| ≤ γ_{L+3}`.
2. **Variance.** `E|x - k| ≤ sqrt(E(x - k)²)`, and `E(x - k)² = σ² + (μ - k)² ≤ S²(1 + κ)`. Therefore:
   - the computed variance differs from `σ²` by at most about `(3γ_{L+3} + 2u) S²(1 + κ)`;
   - the clamp cannot increase that error.
3. **Denominator.** It has relative error at most `1.5 γ_{L+4} (1 + κ) + 1.5u`.
4. **Mean.** It has absolute error at most `γ_{L+1} sqrt(1 + κ) S + u|μ|`.
5. **Output.** The output adds two roundings:

   `|y' - y| ≤ γ_{L+1} sqrt(1 + κ) + u|μ|/S + |y| (1.5 γ_{L+4} (1 + κ) + 3.5u)`

[workload.output_bound](workload.py) evaluates this bound.
`κ` depends on the data, so the experiment checks a per-plane premise.
It computes `κ`, `|μ|/S` and the largest exact `|y|` of every plane in FP64.
The bound is affine in `|y|`, so the experiment requires it to stay within `atol + rtol·|y|` at both ends of each plane's output range.
On both original-shape seeds the premise holds on all 7168 planes: `κ ≤ 3.02`, `|y| ≤ 1.75`, and the largest bound/criterion ratio is 0.872.
For upstream `torch.rand` inputs `κ` is at most about 3, and the bound stays within the criterion while `|y| ≤ 3.99`.

The bound is not uniform.
If a plane's first element is a far outlier, `κ` grows like `(x[p,0] - μ)²/S²` and the bound no longer guarantees the criterion.
The `outlier_shift` small family exercises that case for exactness only.
A uniform bound would need a Welford/Chan combine, which costs one division per element; see the coordination note on [#239](https://github.com/ut-infraai/kcert/issues/239#issuecomment-6380541753).
Agreement with PyTorch's own Welford result remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
Measured against FP64, the largest mean error is 5.1e-7 S and the largest denominator relative error is 8.6e-7.
The largest output difference from actual eager PyTorch is 1.9e-6.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover three trees and 12 input families:

- the trees `(3,4,8,4,2)` and `(2,16,32,4,4)` run every family at active planes zero, one and all, and with a partial final plane for stage 4;
- the families are the upstream distribution, mixed signs, constant planes (the #239 value), a large offset, an outlier shift, a variance near `eps`, signed zeros, subnormals, mixed magnitudes, overflow, infinities and NaNs;
- the tree `(2,2,4096,4,32)` has the original packet count and combine widths. It is slow to model, so it runs only the uniform, constant and NaN families at zero and full activity (`run.py --shapes 2x2x4096x4x32 --label=-wide`).

They compare every byte of the candidate pipeline with the ordered original sources and with the independent NumPy [oracle](workload.py).
They also replay every stage and the pipeline in fresh processes.

```sh
python3 bench/problems/kernelbench_instance_norm/run.py --output outputs/instance-norm-288/model \
  --shapes 3x4x8x4x2,2x16x32x4x4 --label=-narrow
python3 bench/problems/kernelbench_instance_norm/run.py --output outputs/instance-norm-288/model \
  --shapes 2x2x4096x4x32 --label=-wide
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_instance_norm/run.py --native \
  --output outputs/instance-norm-288/native --shapes 3x4x8x4x2,2x16x32x4x4 --label=-narrow
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_instance_norm/run.py --native --smoke \
  --output outputs/instance-norm-288/sanitized
```

The original-shape runner generates seeded `torch.rand` inputs on the device, so no tensor is written to disk.
It holds `/tmp/kcert-gpu.lock` for every native phase and uses physical GPU 1.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_instance_norm/experiment.py --output outputs/instance-norm-288/full \
  --plans u4 --label confirmed-seed20261024 --seed 20261024 --repetitions 40 --rounds 2 --stage-times
```

The runner constructs each registered plan from the unchanged sources and saves the stage emissions and replay records.
It reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
It then checks the following, before and after timing:

- every output element, bitwise against the exact-trace device oracle;
- every word of the six workspace buffers;
- every input element, regenerated from the seed;
- 256-byte guards before and after every allocation.

The device oracle evaluates the source trace with explicit elementwise PyTorch operations.
NumPy reproduces it bitwise on four sampled complete planes.
The runner also applies the pinned criterion against the actual eager Model.
Inactive-output checks run 77 and 0 active planes, and a final plane with 37 inactive elements.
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

- KDV starting revision: `60e1a9d2` (`origin/main`). KernelBench revision `423217d9`, level 1 problem 34.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the confirmed runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.
- Pipeline identity SHA-256 `e0e07a963e021823f72e3da38417329a5fc46cea2170bff31340abebb3051963`.

### Selected registered schedule

Plan `u4` applies only registered passes to the unchanged sources:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| moments | `index.narrow_readonly [32]`, `loop.unroll_hint 4`, `loop.map_output_folds_tiled [7168, 256, 4]` static | 28672 × 256 | 32 | 4.345 |
| combine | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [7168, 32, 1]` static | 7168 × 32 | 80 | 0.068 |
| stats | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [7168, 32]` | 7168 × 32 | 54 | 0.015 |
| normalize | `loop.parallelize [458752, 1024]`, `loop.vectorize 4` | 458752 × 1024 | 28 | 8.840 |

No stage uses spills, local memory or shared memory.

- **Moments.** Four `LDG.E.128` loads per unrolled row-loop iteration, `sub.rn`, `add.rn` and `mul.rn` only. It reads 7 GiB at about 1.73 TB/s.
- **Stats.** Emits `sqrt.rn.f32`.
- **Normalize.** One `LDG.E.128`, four `div.rn.f32` and one `STG.E.128` per packet, with the original alignment fallback and scalar tail. It moves 14 GiB at about 1.70 TB/s.

The selected emissions, replay records, build receipts and SASS are in evidence/selected.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **13.251584** ± 0.0078 | 17.734655 | 14.074368 ± 0.0183 | **1.0621×** |
| 20261024 | device events | 13.273600 ± 0.1174 | 17.923073 | 14.284800 ± 0.1261 | 1.0762× |
| 20261024 | synchronized host | 13.278458 | 17.909673 | 14.235610 | 1.0721× |
| 20261025 | queued device events | **13.251584** ± 0.0070 | 17.767424 | 14.065664 ± 0.0138 | **1.0614×** |
| 20261025 | device events | 13.279744 ± 0.1157 | 17.959936 | 14.311936 ± 0.0946 | 1.0777× |
| 20261025 | synchronized host | 13.290036 | 17.991129 | 14.317657 | 1.0773× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 6.2% over warmed `torch.compile`.
In that scope the slowest KDSL sample (13.271 and 13.264 ms) is faster than the fastest `torch.compile` sample (14.038 and 14.037 ms) on both seeds.
Two earlier runs of the same plan and seeds, before the premise check was added, measured 1.0621× and 1.0617× queued.
Eager PyTorch runs separate statistics and transform kernels and is 1.34× slower than KDSL.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, all 1,879,048,192 outputs and every word of `s1`, `s2`, `t1`, `t2`, `mean` and `denom` match the exact-trace oracle bitwise, before and after timing. Every output meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch; the largest absolute differences are 1.79e-6 and 1.91e-6. |
| Oracle cross-check | NumPy reproduces the device oracle bitwise on complete planes 0, 1, 3584 and 7167, at every stage and for the output. |
| Inputs, guards and inactive bytes | All 7,516,192,768 input bytes are regenerated and compared after each validated launch. Every 256-byte guard is unchanged. With 77 and 0 active planes, every inactive workspace and output byte keeps its poison pattern. With all planes and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Source-bound premise | Holds on every plane of both seeds; the largest bound/criterion ratios are 0.872 and 0.869. |
| Small complete callers | Modeled: 74 complete pipeline callers over the trees `(3,4,8,4,2)` and `(2,16,32,4,4)` and all 12 families. In each one the candidate equals the ordered original sources over every byte, and the original sources match the NumPy oracle exactly, except that 5104 NaN cells compare by class. Wide tree `(2,2,4096,4,32)`: 7 more callers (uniform, constant and NaN families at zero and full activity, and a partial final plane), with the same result; 20612 NaN cells compare by class. Native: the same 74 callers on GPU 1 with 64-byte external guards, compared with both the modeled sources and the oracle. Ten of them also run the normalize stage alone at pointer residues 0, 4 and 12. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 7 instrumented pipeline callers (28 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for small and original-shape sources. |

### Schedule search and losing trials

All screens use complete validation and 12 interleaved samples per operation; values are queued medians in ms.

| Plan | Change from `u4` | Operator | Moments | Normalize | Record |
| --- | --- | ---: | ---: | ---: | --- |
| `u4` | selected | 13.243 | 4.343 | 8.841 | screen 2 |
| `u8`, `u16` | stage-1 unroll | 13.250, 13.249 | 4.346, 4.345 | 8.841, 8.840 | screen 1 |
| `u8-b128`, `u8-b512` | stage-1 block of 128 or 512 | 13.256, 13.258 | | | screen 1 |
| `u8-g3584`, `u8-g1792`, `u16-g1792` | two or four planes per stage-1 block row | 13.384, 13.415, 13.364 | 4.477, 4.505, 4.460 | | screen 2 |
| `u4-n917504x512` | 512-thread normalize blocks | 13.274 | | 8.863 | screen 2 |
| tree `[128, 2048]`, `[16, 32]` | 512-element stage-1 folds | 13.138 | 4.268 | 8.842 | record |

The 512-element tree is 0.8% faster but has `L = 557`.
Its source bound then guarantees the criterion only for `|y| ≤ 0.33`, so it is not selected.
No hand-edited prototype was needed, and no capability issue was required.

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the four stages over complete caller memory. The host enqueues the four verified launches in order on one stream.
- The relation to the exact InstanceNorm is the first-order source bound above, under a per-plane premise that the runner checks in FP64. No universal equivalence to PyTorch's Welford reduction is claimed.
- The source spells `a - b` as `a + b * -1` because public intake refuses `arith.subf`. The two are bitwise equal for every non-NaN result by IEEE 754 definition. This is a property of the source formulation, not a KDSL theorem.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises. The pinned LLVM backend performs the 16-byte load combination and the negation fold.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 7 GiB original-shape run.
- Clocks were not fixed. The margin holds on this device, shape and toolchain.
