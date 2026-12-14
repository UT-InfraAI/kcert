# KernelBench Level 2 #67 and #73

The pinned [KernelBench Level 2 tree](https://github.com/ScalingIntelligence/KernelBench/tree/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2) supplies both Models. The common loader verifies each file against the repository's SHA-256 table and runs the actual training-mode Model with PyTorch default precision settings.

| Problem | Input and convolution | Source SHA-256 |
| --- | --- | --- |
| #67 | FP32 `[128,8,256,256]`, biased unpadded 3×3, 64 output channels | `3a9572034d80dd060bb523e1d265aa941113a8044ecd30c614e764fdf029d94a` |
| #73 | FP32 `[128,8,128,128]`, biased unpadded 3×3, 64 output channels | `5c2d1c40a5ba00505f8c18579b377052c92ecce39bb3c405dba42ee05a1d7740` |

## Source and refinement boundaries

- #67 uses the guarded direct `contraction.tf32_mma` schedule with grid 216. The first spatial fold reads each convolution result once, adds the channel bias and applies the declared `fp32-erf-approx/v1` GELU. The second fold adds the partials and divides by 64,516. The source follows the default exact-erf formula in the pinned Torch CUDA implementation. [Torch CUDA GELU](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/ActivationGeluKernel.cu)
- #73 uses the strict `contraction.ordered_fp32_conv` tile `[64,64,40,16,64,2,1]` and the shifted-moment pattern from #52. Ordered partial folds cover height, batch and width for each channel. Biased variance plus epsilon feeds normalization, while Bessel-corrected variance feeds the fixed-momentum running update. The affine result is multiplied by two. The pipeline reads the old running vectors and returns the next vectors. The caller commits both vectors and increments its signed i64 counter after a successful training invocation, with a representable nonnegative successor. Both state transitions are checked against the pinned Model. [Torch BatchNorm module](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/torch/nn/modules/batchnorm.py), [Torch cuDNN BatchNorm binding](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cudnn/BatchNorm.cpp)

The sources use existing registered launch, readonly index narrowing, loop unroll and fold/output mapping. Each active output has one writer under the caller contract. #67 permits a prefix of convolution rows and a possibly shorter prefix of final rows. #73 permits full convolution and statistics with a prefix of final words, or zero activity throughout. Readonly parameters and distinct outputs are checked at admission.

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_67_73/ChainPolicy.v) proves the #67 spatial partition and composes the existing guarded contraction, declared GELU and finite ordered-sum error bounds. #73 reuses `l2cn_batch_moments_order`, `l2z60_ordered_lane` and shifted moments. Its proofs transport convolution and affine normalization error through scale two, derive a variance bound from scale perturbation, then transport Bessel correction and fixed-momentum word updates. The evaluated certificates use FP64 arithmetic with explicit slack. The public compiler and hardware assumption boundary are shared with the existing passes.

### Opt-in direct #67 convolution with caller premises

`--guard-free-direct` uses the existing grid-216 direct `mma.sync` convolution and the original NCHW caller views. The mixed pipeline selects the premised direct-window theorem for the unpadded window. The benchmark verifies that each input and weight word is finite with magnitude below `2^56` and is zero or normal before launching the candidate. The guard-free kernel retains the TF32 rounding, FP32 accumulation, and shared-memory synchronization of the archived producer.

The convolution publishes the same `y[b,c,h,w]` view. With `--tanh-gelu`, the existing next stage reads that view, adds the channel bias, applies the declared hardware-tanh GELU, and sums the original ordered partials. The final fold and division by 64,516 retain their original source. The original model uses exact-erf GELU. The direct route therefore uses the same three accuracy tiers as the padded experiment.

```sh
python3 -IB bench/problems/kernelbench_l2_67_73/experiment.py \
  --problem 67 --guard-free-direct --tanh-gelu --accuracy-tiers \
  --full-checks --graph-timing --torch-tf32 --seed "$seed" \
  --upstream "$level2" --output "$out" --label direct-tanh
```

The sealed compiler regression covers the original full, partial and empty caller bindings. Native execution and timing of this opt-in remain pending.

## Validation and timing scope

The runner regenerates identical resident inputs for all contenders with Torch seed 42 for the Model and per-batch device input seeds. It verifies every original output against pinned eager at `atol=rtol=1e-4`. #67 checks every native convolution word against the rounded-product envelope and samples the exact integer source budget, then checks every partial and final word against independent C GELU and FP32 folds. Compact fixtures check every supported TF32 word against both exact integer budgets and check exceptional fallback words against the ordered source. #73 checks every convolution word against the ordered FMA source, every moments/affine/state word against an independent FP32 trace, and both caller state transitions against eager. Both check full, partial and zero activity, unchanged input and parameter words, inactive words, guards, poisoned graph replay and post-timing output. Each compact matrix covers 12 callers across uniform, zero, rounding and exceptional inputs at three activity levels. Exceptional comparisons treat NaNs by class. Native memcheck, racecheck and synccheck repeat the same 12 callers against the immutable receipts.

Timed scopes cover the complete resident operator with device events and CUDA graph replay. #73 timing includes producing both next running vectors from resident old state. The host state commit and counter increment sit at the caller boundary. The PyTorch Model mutates its resident running vectors and counter each invocation. Each invocation executes the same fixed-momentum update, and training normalization uses the current batch's moments. Baseline ratios use the faster of pinned eager and warmed `torch.compile(fullgraph=True)` for each seed and scope, even if compile's result exceeds eager tolerance.

## Original results

| Problem | Seed | Events KDSL / eager / compile (ms) | Graph KDSL / eager / compile (ms) | Events | Graph |
| --- | ---: | ---: | ---: | ---: | ---: |
| #67 | 20261026 | 4.699 / 17.584 / 5.385 | 4.730 / 17.441 / 5.109 | 1.146× | 1.080× |
| #67 | 20261154 | 4.739 / 17.570 / 5.358 | 4.682 / 17.503 / 5.111 | 1.131× | 1.092× |
| #73 | 20261026 | 2.214 / 6.564 / 1.984 | 2.201 / 6.483 / 1.783 | 0.896× | 0.810× |
| #73 | 20261154 | 2.218 / 6.615 / 2.104 | 2.201 / 6.488 / 1.787 | 0.949× | 0.812× |

#67 wins on both seeds and in both scopes. The composed numerical bound is conservative, and the eager tolerance claim comes from checking every observed output. #73 passes the source, eager and state checks and remains below the faster compiled baseline.

Compile's captured #73 output exceeded eager tolerance on 98,443,952 and 98,435,212 words. The table retains those timings. #73's larger maximum observed absolute difference from eager across the two seeds was 2.48e-05.

The original summaries, proof and caller checks and manifest accompany the raw evidence.

## Development screens

The strict #67 development screen was below the faster baseline at 0.72× events and 0.72× graph. Guarded TF32 preserved eager tolerance and measured 1.10× in both scopes. #73 guarded TF32 failed the eager diagnostic on 98,443,910 of 130,056,192 outputs with maximum error 41.53× the tolerance. The strict #73 screen passed and measured 0.86× events and 0.81× graph. Its output pass moved 1.04 GB in 0.635 ms and the moments pass read 0.52 GB in 0.380 ms. The observed graph gap is about 0.41 ms. A shared producer that accumulates channel partials before the convolution output leaves the tile could eliminate the separate moments read. Such a mapping would need a shift available to each tile, a checked partial publication layout and a rounding bound for the new fold.

### Moment fusion screen (#543)

A development screen measured that fusion before building it. The prototypes are hand edits of the emitted strict conv kernel, so they carry no refinement claim. Each thread folds the shifted deviations and squares of its four columns for each of its eight rows. A shuffle reduction over the 16 column lanes then publishes one pair of partials per row and column tile, 2,040,768 words each. Every variant's partials matched float64 sums of the kernel's own words within 4.1e-7 relative error.

The table gives medians from one process with the pinned weights, 60 shuffled interleaved repetitions and load average 23.7. Ratios use the faster baseline, which was compile in both scopes (2.182 ms events, 1.802 ms graph).

| Variant | Conv-stage kernel (ms) | Graph (ms) | Events ratio | Graph ratio |
| --- | ---: | ---: | ---: | ---: |
| Existing pipeline | 1.273 (plus moments 0.382) | 2.260 | 0.960× | 0.797× |
| Shift after bias, multiply then add, 64-shuffle all-reduce | 1.430 | 2.055 | 1.055× | 0.877× |
| Shift after bias, multiply then add, 15-shuffle reduce-scatter | 1.355 | 1.989 | 1.091× | 0.906× |
| As above, with an FMA square | 1.345 | 1.977 | 1.096× | 0.911× |
| As above, with the shift in accumulator space | 1.320 | 1.954 | 1.111× | 0.922× |
| Bound: no epilogue cost, moments pass removed | 1.273 | 1.907 | 1.137× | 0.945× |

Fusion lifts the events scope above parity. Graph scope stays below 0.95× even at the zero-cost bound. That bound is the conv (1.27 ms), the output pass (0.638 ms) and the two small stages. In a separate run, the output pass and a plain 520 MB device copy both took 0.634 ms, so all remaining headroom sits in the strict conv. The strict conv tile screen found nothing faster than `[64,64,40,16,64,2,1]`. Every other stack-free registered tile measured 1.37–2.76 ms. Tiles with K windows of 24 or 32 spill. Windows of 36, and a 64×128 tile with a 40-word window, fail the printer's premises. The moment fusion therefore needs a faster strict tile before it can reach graph parity, and was not implemented. Screen record · Prototype scripts

## Reproduction

Activate the pinned native toolchain, fetch the two pinned Model files into `$models`, and set `KCERT_SOURCE_CORE` to the freshly extracted sealed compiler. The original and compact native runners use the common GPU lock. The recorded device is the A100 PCIe selected with `CUDA_VISIBLE_DEVICES=1`, using `/tmp/kcert-gpu.lock`.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination "$build"
export KCERT_SOURCE_CORE="$build/public-native/source_core"
for problem in 67 73; do
  for seed in 20261026 20261154; do
    python -I -B bench/problems/kernelbench_l2_67_73/experiment.py \
      --problem "$problem" --seed "$seed" --graph-timing --upstream "$models" \
      --output "$results/original" --label "l2-$problem-original-$seed"
  done
  python -I -B bench/problems/kernelbench_l2_67_73/small.py \
    --problem "$problem" --output "$results/modeled-$problem"
  python -I -B bench/problems/kernelbench_l2_67_73/small.py \
    --problem "$problem" --callers --output "$results/callers-$problem"
  python -I -B bench/problems/kernelbench_l2_67_73/small.py \
    --problem "$problem" --native --output "$results/native-$problem"
done
```

Run each compact receipt again under all three sanitizer tools.

```sh
for problem in 67 73; do
  for mode in memcheck racecheck synccheck; do
    compute-sanitizer --launch-timeout 120 --target-processes application-only \
      --error-exitcode 86 --tool "$mode" python -I -B \
      bench/problems/kernelbench_l2_67_73/small.py --problem "$problem" --native \
      --reuse-native "$results/native-$problem" --output "$results/$mode-$problem"
  done
done
```

## Three-component convolution follow-up

#73 now reach parity in both resident scopes on both independent seeds with
an explicit `contraction.split_tf32_conv` request. The source remains its TF32
RNA chain; the three-product native kernel has its own correction-inclusive
source budget and an independently checked raw-convolution bound. The unchanged
exact tail composes with that bound. See the shared result and evidence
for timings, complete checks, commands and the explicit device-premise limitation
from #588. The hash-matched measured high and residual operands contain no
subnormals; the host guard rejects subnormal MMA operands before launch.
