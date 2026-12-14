# KernelBench FP32 BatchNorm2d (training mode)

This study tracks [issue #306](https://github.com/ut-infraai/kcert/issues/306), part of wave 3 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.BatchNorm2d(64)` to an FP32 `[64, 64, 512, 512]` input, 4 GiB in and 4 GiB out.
The module is in its default training mode, and the pinned evaluator never calls `eval()`.
So the output uses batch statistics: for each of the 64 channels, the biased mean and variance over `D = N·H·W = 2^24` elements, and `y = (x - mean) / sqrt(var + eps)`, with `eps = 1e-5`, weight 1 and bias 0.
The evaluator compares only `y`, with `torch.allclose(atol=1e-4, rtol=1e-4)`.
[problem.json](problem.json) records the source, evaluator and MIT-license identities at KernelBench `423217d9`.

## Running statistics

Training mode also updates `running_mean` and `running_var` (momentum 0.1, unbiased variance) and increments `num_batches_tracked`.
The evaluator compares none of these, but they are caller-visible, so the operator computes both running statistics:

- `running_mean' = running_mean·0.9 + mean·0.1`;
- `running_var' = running_var·0.9 + ((var·D) / (D - 1))·0.1`.

They are separate outputs computed from the old values, a functional update.
The source contract keeps every output separate from every input, so the update is not in place.
The integer counter `num_batches_tracked` is not computed: with a fixed momentum it affects no value.
The eager and `torch.compile` baselines perform their own in-place updates inside the timed call.

## Source algorithm

The source uses the one-pass shifted-data (assumed-mean) algorithm of the [InstanceNorm study](../instance_norm/README.md) (#288).
The shift of channel `c` is the first element of its first plane, `k_c = x[0, c, 0, 0]`, and `d = x - k_c`.
Every difference is a strict FP32 `arith.subf` ([#293](https://github.com/ut-infraai/kcert/issues/293), [guide](../../../../../docs/FP32_SUBTRACT_GUIDE.md)).

[workload.py](workload.py) generates the stage sources for any tree `(N, C, rows, columns, lanes, f_1, …, f_k)`.
The [small fixture](stages) uses the tree `(2, 3, 2, 16, 4, 2, 2)`.
At the original shape the tree is `(64, 64, 128, 2048, 8, 16, 16)`:

- Each plane is a row-major `[128, 2048]` block, split into 256 packets of 8 adjacent columns.
- The 64 × 256 = 16384 packets of a channel are its stage-1 owners, numbered `j = n·256 + column`.

| Stage | Source | Computation |
| --- | --- | --- |
| 1 | [moments](stages/moments/source.mlir) | For every owner, a zero-initialized two-carry fold over 128 increasing rows. Each row adds the pairwise sum `((d0+d1)+(d2+d3))+((d4+d5)+(d6+d7))` of its eight `d` values, and the same pairwise sum of their squares |
| 2 | [combine1](stages/combine1/source.mlir) | The 16384 partials of each channel, viewed as `[16, 1024]`: one two-carry fold per column over increasing rows |
| 3 | [combine2](stages/combine2/source.mlir) | The 1024 partials viewed as `[16, 64]`, folded the same way |
| 4 | [stats](stages/stats/source.mlir) | One increasing two-carry fold of the 64 values of each channel. Then `m1 = t1/D`, `var = max(t2/D - m1·m1, +0)`, `mean = k_c + m1`, `denom = sqrt(var + eps)` and the two running statistics |
| 5 | [normalize](stages/normalize/source.mlir) | `y[i] = (x[i] - mean[c]) / denom[c]` with `c = (i / (H·W)) % C`, for every active `i` |

Every addition, subtraction, multiplication and division, and the square root, is one nearest-even FP32 operation fixed by the source.
No pass changes any operation order, and no fast-math flag is used.
`D = 2^24`, so both divisions by `D` are exact unless the result is subnormal.
`eps`, `0.1` and `0.9` are the FP32 values nearest to the decimal constants.

The operator is one `runtime.compiler.pipeline.SourcePipeline` of these five exact sessions.
The shared caller has these arguments:

- the 14 allocations `x`, `s1`, `s2`, `t1_1`, `t2_1`, `t1_2`, `t2_2`, `running_mean`, `running_var`, `mean`, `denom`, `new_running_mean`, `new_running_var` and `y`;
- `channels` for stages 1 to 4;
- `count` for stage 5.

The operator passes `channels = 64` and `count = 2^30`.
Readable views are fully initialized, every output is separated from every other view, and the stage-1 `x` view is 16-byte aligned.
The pipeline checker re-intakes each source, replays each schedule and checks the shared allocation table.
[SourcePipeline.v](../../../../../src/framework/SourcePipeline.v) proves that every accepted pipeline refines the ordered original sources over complete caller memory.

### Why this algorithm

The operator is memory-bound.
Warmed `torch.compile` emits a Welford split reduction (2.39 ms) and one pointwise kernel (5.10 ms): three passes over the tensor in 7.48 ms.
A KDSL stage cannot keep data on chip between stages, so the pipeline also needs three passes: one for the moments and two for the normalize.
The win must therefore come from the efficiency of each pass.

The first-element shift of InstanceNorm needs a short reduction path, because its first-order bound grows with the number of rounded additions `L` on each path.
For `torch.rand` inputs the shift condition `κ` can reach 3, and the bound then needs `L ≲ 365`.
Measured stage-1 forms, all with complete validation (see the screen summary):

| Stage-1 form | `L` | Moments, 256-byte offset (ms) | Moments, aligned (ms) | Pipeline vs `torch.compile`, best |
| --- | ---: | ---: | ---: | --- |
| Serial carry pair over 64 rows × 4 lanes (InstanceNorm form) | 315 | 2.48 | | 0.992× |
| One carry pair per lane, all stored | 315 | 2.56 | | 0.981× |
| Lane carries summed in the owner | 334 | 2.50 | | 0.989× |
| Kahan-compensated 1024-element owners | 96 | 2.42 | 2.42 | 1.002× |
| Blocked owner (block sums added to a carry) | 227 | 2.44 | | 1.002× |
| **Row-pairwise owner, 128 rows × 8 lanes** | **223** | 2.44 | **2.39** | **1.005×**, selected |

Moments times are queued medians of the stage launched alone. The payload offset is explained in the last finding below.
For Kahan, `L` counts the compensated owner as three units: its per-term perturbation is `2u + O(n u²)` (Goldberg 1991, Theorem 8).
A sequential 1024-element owner would be as fast, but its path length (about 1100) breaks the bound.
Public intake admits a nested fold, but `loop.map_output_folds_tiled` refuses it with `unproved-premise`.

Two findings from the search:

- **Owner length.** Longer stage-1 owners are faster. Fewer owners mean fewer partial stores and fewer per-owner prologues. The row-pairwise form keeps one serial carry chain per row instead of one per element. An owner covers 1024 elements, the path stays at 130 additions, and the arithmetic is the same as a plain sum.
- **Payload alignment.** The resident harness first placed each payload 256 bytes after the start of its allocation, behind its guard. That offset slowed every 4 GiB streaming read by about 2%, for the moments cubin from 2.385 ms to 2.437 ms. The runner now uses 4096-byte guards, so every payload is page-aligned, like a fresh PyTorch allocation. The baselines read the same `x` buffer.

## Numerical boundary

KDSL proves each stage exact against its own source.
The relation between the source and the exact BatchNorm is the InstanceNorm first-order error analysis ([README](../instance_norm/README.md#numerical-boundary)), with `D = 2^24` and this tree's path length:

- `L = 3 + 127 + 15 + 15 + 63 = 223` rounded additions on every leaf-to-root path. The terms are the pairwise row sum, the stage-1 carry, the two combine levels and the stats fold. Each zero-initialized fold's first addition is exact.
- With `u = 2^-24`, `γ_L = Lu/(1 - Lu)`, `S = sqrt(σ² + eps)` and `κ = (μ - k)²/S²`, the output error is at most

  `γ_{L+1} sqrt(1 + κ) + u|μ|/S + |y| (1.5 γ_{L+4} (1 + κ) + 3.5u)`.

[workload.output_bound](workload.py) evaluates this bound, and the runner checks it on every channel in FP64.
The bound is affine in `|y|`, so the check at both ends of each channel's output range covers every output.
For any `torch.rand` input, `κ ≤ 3` and `|μ|/S ≤ 1.74`.
The bound then stays below the criterion at every `|y|`: its ratio to `atol + rtol|y|` is 0.27 at `y = 0` and tends to 0.83.
On both original-shape seeds the largest ratio is 0.612, with `κ ≤ 2.99` and `|y| ≤ 1.733`.

The guarantee is not uniform over all inputs.
A far outlier at `x[0, c, 0, 0]` makes `κ` large; the `outlier_shift` small family exercises that case for exactness only.
Agreement with PyTorch's own Welford result remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
Measured against FP64, the largest mean error is 4.2e-7 S, and the largest denominator relative error is 7.3e-7.
The largest output difference from actual eager PyTorch is 3.7e-6; for `torch.compile` it is 2.7e-6.
The updated running statistics differ from eager's by at most 1.9e-8 (mean) and 6.0e-8 (variance).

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

- The trees `(2,3,2,16,4,2,2)` and `(3,2,4,32,8,2,2)` run every family at active channels zero, one and all. One active channel runs the first plane only. The uniform family also runs with a partial final plane.
- The families are the upstream distribution, mixed signs, constant channels (the #239 value), a large offset, an outlier shift, a variance near `eps`, signed zeros, subnormals, mixed magnitudes, overflow, infinities and NaNs. The running statistics are seeded random values.
- The tree `(1,2,2,2048,8,16,16)` has the original lane width, columns and fanouts. It is slow to model, so it runs only the uniform, constant and NaN families at zero and full activity.

They compare every byte of the candidate pipeline with the ordered original sources and with the independent NumPy [oracle](workload.py).
They also replay every stage and the pipeline in fresh processes.

```sh
python3 bench/problems/kernelbench_batch_norm/run.py --output outputs/batch-norm-306/model \
  --shapes 2x3x2x16x4x2x2,3x2x4x32x8x2x2 --label=-narrow
python3 bench/problems/kernelbench_batch_norm/run.py --output outputs/batch-norm-306/model \
  --shapes 1x2x2x2048x8x16x16 --label=-wide
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_batch_norm/run.py --native \
  --output outputs/batch-norm-306/native --shapes 2x3x2x16x4x2x2,3x2x4x32x8x2x2 --label=-narrow
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_batch_norm/run.py --native --smoke \
  --output outputs/batch-norm-306/sanitized
```

The original-shape runner generates seeded `torch.rand` inputs on the device, so no tensor is written to disk.
It holds `/tmp/kcert-gpu.lock` for every native phase and uses physical GPU 1.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_batch_norm/experiment.py --output outputs/batch-norm-306/full \
  --plans u2-b128 --label confirmed-seed20261024 --seed 20261024 --repetitions 40 --rounds 2 --stage-times
```

The runner constructs each registered plan from the unchanged sources and saves the stage emissions and replay records.
It reconstructs every stage and the whole pipeline in fresh processes and builds receipt-bound cubins.
It then checks the following, before and after timing:

- every output element, bitwise against the exact-trace device oracle;
- every word of the six workspace buffers, `mean`, `denom` and both running-statistic outputs;
- every input element, regenerated from the seed, and both running-statistic inputs;
- 4096-byte guards before and after every allocation.

The device oracle evaluates the source trace with explicit elementwise PyTorch operations.
NumPy reproduces it bitwise on four sampled complete channels.
The runner also applies the pinned criterion against the actual training-mode eager Model, and compares the running statistics with the Model's updated buffers.
Inactive-output checks run 37 and 0 active channels, and a final plane with 37 inactive elements.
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

- KDV starting revision: `d9d03fc9` (`origin/main`). KernelBench revision `423217d9`, level 1 problem 33.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), torch `2.11.0+cu128`. No other compute process used GPU 1 during the confirmed runs.
- Strict backend: CUDA 12.3 ptxas, strict FP32 with no flush-to-zero or fast math.
- Pipeline identity SHA-256 `062d0f55e7364ad3e583ee5d56290ff305a0452c9841d2b22fc83329cdcfdab8`.

### Selected registered schedule

Plan `u2-b128` applies only registered passes to the unchanged sources:

| Stage | Passes | Launch | Registers | Alone, queued (ms) |
| --- | --- | --- | ---: | ---: |
| moments | `index.narrow_readonly [32]`, `loop.unroll_hint 2`, `loop.map_output_folds_tiled [64, 128, 128]` static | 8192 × 128 | 28 | 2.392 |
| combine1 | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [64, 256, 4]` static | 256 × 256 | 32 | 0.013 |
| combine2 | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds_tiled [64, 64, 1]` static | 64 × 64 | 32 | 0.007 |
| stats | `index.narrow_readonly [32]`, `loop.unroll_hint 16`, `loop.map_output_folds [64, 32]` | 64 × 32 | 58 | 0.008 |
| normalize | `loop.parallelize [262144, 1024]`, `loop.vectorize 4` | 262144 × 1024 | 28 | 5.042 |

No stage uses spills, local memory or shared memory.

- **Moments.** Two `LDG.E.128` loads per row, four per unrolled iteration, then `sub.rn`, `mul.rn` and `add.rn` only. It reads 4 GiB at about 1.80 TB/s.
- **Stats.** Emits `sqrt.rn.f32` and one `div.rn.f32`. LLVM turns the two exact divisions by `2^24` into multiplications by `2^-24`, which give the same bits.
- **Normalize.** One `LDG.E.128`, four `sub.rn.f32`, four `div.rn.f32` and one `STG.E.128` per packet, with the original scalar tail. It moves 8 GiB at about 1.70 TB/s, faster than the `torch.compile` pointwise kernel (5.10 ms).

The selected emissions, replay records, build receipts and SASS are in evidence/selected.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **7.444480** ± 0.0067 | 17.305600 | 7.484416 ± 0.0072 | **1.0054×** |
| 20261024 | device events | 7.460864 ± 0.0730 | 17.494016 | 7.604224 ± 0.0968 | 1.0192× |
| 20261024 | synchronized host | 7.4635 | 17.4986 | 7.6060 | 1.0191× |
| 20261025 | queued device events | **7.443456** ± 0.0062 | 17.302976 | 7.484416 ± 0.0085 | **1.0055×** |
| 20261025 | device events | 7.461376 ± 0.0731 | 17.533953 | 7.637504 ± 0.1063 | 1.0236× |
| 20261025 | synchronized host | 7.4638 | 17.5404 | 7.6359 | 1.0231× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 0.55% over warmed `torch.compile`.
In that scope the slowest KDSL sample (7.4588 ms on both seeds) is faster than the fastest `torch.compile` sample (7.4650 and 7.4660 ms).
Eager PyTorch runs cuDNN's single-kernel training BatchNorm and is 2.3× slower than KDSL.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, the checks below hold before and after timing:<br>• All 1,073,741,824 outputs match the exact-trace oracle bitwise.<br>• Every word of the six partial buffers, `mean`, `denom` and both running-statistic outputs matches.<br>• Every output meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch; the largest absolute differences are 3.7e-6 and 3.2e-6. |
| Oracle cross-check | NumPy reproduces the device oracle bitwise on complete channels 0, 1, 32 and 63, at every stage and for the output. |
| Inputs, guards and inactive bytes | • All 4,294,967,296 input bytes are regenerated and compared after each validated launch, and both running-statistic inputs are unchanged.<br>• Every 4096-byte guard is unchanged.<br>• With 37 and 0 active channels, every inactive workspace and output byte keeps its poison pattern.<br>• With all channels and 37 fewer active elements, the 148 trailing output bytes are unchanged. |
| Source-bound premise | Holds on every channel of both seeds; the largest bound/criterion ratios are 0.611 and 0.612. |
| Small complete callers | • Modeled: 74 complete pipeline callers over the trees `(2,3,2,16,4,2,2)` and `(3,2,4,32,8,2,2)` and all 12 families. In each, the candidate equals the ordered original sources over every byte, and the sources match the NumPy oracle exactly, except that 3654 NaN cells compare by class.<br>• Wide tree `(1,2,2,2048,8,16,16)`: 7 more callers, with the same result; 9292 NaN cells compare by class.<br>• Native: the same 74 callers on GPU 1 with 64-byte external guards, compared with both the modeled sources and the oracle. Ten of them also run the normalize stage alone at pointer residues 0, 4 and 12. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 7 instrumented pipeline callers (35 launches) and 15 normalize-stage launches at three pointer residues (record). |
| Replay | Every stage history and the pipeline replay byte-identically in fresh processes, for small and original-shape sources. |

### Boundaries

- Each stage is an exact registered refinement of its own source, and `SourcePipeline` composes the five stages over complete caller memory. The host enqueues the five verified launches in order on one stream.
- The relation to the exact BatchNorm is the first-order source bound above. It holds for every `torch.rand` input; for other data it is a per-channel premise that the runner checks in FP64. No universal equivalence to PyTorch's Welford reduction is claimed.
- The running statistics are a functional update in separate outputs; `num_batches_tracked` is not computed.
- Parser, printer, backend, ABI, driver and device correspondence remain external premises. The pinned LLVM backend performs the 16-byte load combination and the exact power-of-two division rewrite.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 4 GiB original-shape run.
- Clocks were not fixed. The margin holds on this device, shape and toolchain, with page-aligned payloads.
