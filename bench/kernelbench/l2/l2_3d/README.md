# KernelBench Level 2 #48 and #60

Both problems are **wins, certified to proved bounds**. All four runs pass pinned eager
allclose for every output. The last two columns compare against the exact real Model
using `1e-4 + 1e-4 |exact|`.

| L2 | Seed | Events ms, KDSL / faster | Events speedup | Graph ms, KDSL / faster | Graph speedup | Bound / tol | Real error / tol |
|---|---:|---:|---:|---:|---:|---:|---:|
| 48 | 20261026 | 1.944 / 3.051 | 1.570× | 1.932 / 2.859 | 1.480× | 9.3517 | 1.03439 |
| 48 | 20261154 | 1.962 / 3.208 | 1.634× | 1.940 / 2.873 | 1.481× | 9.4000 | 0.94013 |
| 60 | 20261026 | 5.073 / 20.510 | 4.043× | 5.056 / 20.074 | 3.970× | 3.4473 | 0.01009 |
| 60 | 20261154 | 5.068 / 20.460 | 4.037× | 5.054 / 20.061 | 3.969× | 3.1904 | 0.01173 |

The reported ratios use the faster pinned eager or warmed `torch.compile(fullgraph=True)`
baseline separately for CUDA events and CUDA graph replay. Each seed runs in a fresh process
at the original shape on physical A100 GPU 1. The matched timing uses two rounds of 20
interleaved samples with five warmups per round.

## Registered schedules and Model fields

**#48** takes NCDHW `[128,3,16,64,64]` to `[128,16,14,62,62]`. The checked
`contraction.tf32_mma [216]` direct convolution uses the original input and weight layouts.
Its epilogue adds the convolution bias, multiplies by the learned `model.scaling_factor`,
applies tanh, multiplies by the learned `model.bias`, and applies sigmoid.
The upstream constructor argument `scaling_factor=2` is unused by the forward method.
Both multipliers are caller words from the seeded Model. The epilogue uses the existing
`loop.parallelize` and `loop.vectorize` mappings and the declared `fp32-exp-approx/v1`
activation words.

**#60** takes NCDHW `[128,3,16,32,32]` to `[128,16,31,63,63]`. The checked
`contraction.ordered_fp32_conv [8,32,32,512,31744]` phase gather implements the strict FP32
transposed convolution with stride 2, padding 1, output padding 0, and dilation 1.
After the convolution bias and swish, GroupNorm reads each batch's four contiguous groups
of four channels. Each group contains 492,156 elements. Shifted moments use the group's first
word as shift. The width owners fold over height, then the next level combines channel and
depth, and the statistics stage combines width. The final stage subtracts the mean, divides by the shifted
standard deviation, applies the learned GroupNorm weight and bias, and applies HardSwish.
The HardSwish multiplies the clamped-gate product by FP32 `0x3e2aaaab`, the pinned CUDA
reciprocal word for (1/6). The real reference uses (1/6) and GroupNorm epsilon (1/100000).
The stages reuse `loop.map_output_folds_tiled`, `loop.map_output_folds`,
`index.narrow_readonly`, `loop.unroll_hint`, and the existing flat mappings.

[The pipeline definitions](workload.py) bind the caller and stage capacities. The input,
parameter, workspace, and output layouts are common to the ordinary and graph launch paths.
The partial #60 caller activates 17 convolution rows, four statistics groups covering 16 channel rows, and
one fewer than the corresponding group output extent to exercise the final vector tail.

## Proof and validation

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_3d/ChainPolicy.v) composes #48's checked TF32 envelope through the bias,
learned products, tanh, and sigmoid in `l2z48_original`. For #60,
`l2z_transposed_axis` relates scatter and gather coordinates, `l2z_group_address`
relates the NCDHW and grouped moment addresses, and `l2z60_ordered_lane` supplies
the strict FMA envelope. `l2z60_original` carries that envelope through bias, swish,
shifted moments with epsilon transport, affine GroupNorm, and reciprocal HardSwish.
The runtime checks evaluate the finite, headroom, fold, and denominator premises
for every original image. The bounds compare against the exact real Models.

The original runner checks every #48 convolution word against
its declared TF32 source budget, with 96 additional exact integer checks per seed.
For #60 it compares every convolution word against an independent strict FMA trace.
The independent FP32 tail supplies every written word after the convolution.
The certificate runner evaluates the composed bound at every output.
Each original run verifies full, partial, and zero activity, every input and parameter
word, both guards of each allocation, every inactive word, poisoned graph replay,
and a full check after timing.

The compact runner checks uniform, zero, rounding, and special-value
fixtures at full, partial, and zero activity. All 24 modeled callers match the complete
ordered source bytes and the independent words, and both modeled pipelines replay in fresh
processes. The #48 modeled fixture uses the ordered TF32 source words, while the native
fixture exercises the registered tensor-core candidate, with exact integer budgets on
supported lanes and exact ordered fallback on lanes with exceptional operands. The #60
native fixture uses the original phase tile and checks strict convolution words and every
GroupNorm intermediate. NaNs in the independent compact comparisons use class equality.
The compact native runs check all 24 callers in each of plain, memcheck, racecheck,
and synccheck. Original-capacity admission checks 8 accepted and 16 refused callers.

The full audit covers 3,125 numerical declarations with their exact reviewed dependency
sets, including all 25 new declarations. The strict and division audits confirm 16,818
and 10 closed results, respectively. The hardware audit checks 62 exact dependency sets.
The extraction allow-list, layer check, admitted-statement check, and all 50 local Level 2
tests pass.

The evidence manifest binds the pinned upstream hashes,
compiler source and executable identities, proof audit, source and contract witnesses,
registered schedules, fresh replays, native receipts, and raw validation and timing records.
The original run summaries retain both seeds and both baselines.

## Reproduce

Fetch the two upstream files at revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1` into `UPSTREAM`. The runner verifies the
committed SHA-256 table.
Use a fresh compiler from this source tree and the pinned CUDA/PyTorch environment.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE="$PWD/OUT/compiler/public-native/source_core"
export CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=8
for problem in 48 60; do
  for seed in 20261026 20261154; do
    python -I -B bench/problems/kernelbench_l2_3d/experiment.py --problem "$problem" \
      --upstream UPSTREAM --output OUT/original --label "l2-$problem-$seed" --seed "$seed" --graph-timing
  done
  python -I -B bench/problems/kernelbench_l2_3d/small.py --problem "$problem" --output "OUT/modeled-$problem"
  python -I -B bench/problems/kernelbench_l2_3d/small.py --problem "$problem" --output "OUT/callers-$problem" --callers
  python -I -B bench/problems/kernelbench_l2_3d/small.py --problem "$problem" --output "OUT/native-$problem" --native
  for tool in memcheck racecheck synccheck; do
    compute-sanitizer --tool "$tool" --launch-timeout 120 --target-processes application-only --error-exitcode 86 \
      python -I -B bench/problems/kernelbench_l2_3d/small.py --problem "$problem" --native \
      --reuse-native "OUT/native-$problem" --output "OUT/$tool-$problem"
  done
done
```
