# Level 2 #27 · Conv3d, HardSwish, GroupNorm and channel means

The pinned Model applies biased, unpadded Conv3d with a 4×4×4 kernel from
3 to 16 channels on `[1024,3,16,32,32]` FP32 inputs. HardSwish and affine
GroupNorm with four groups follow. The Model averages the three spatial
axes, producing `[1024,16]`. The source is pinned at KernelBench revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1` and SHA-256
`29f0c5f4ddc5b3b7db30e61402fcb6aee535e03274b616a11218893a7c7546bb`.
[Pinned Model](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/27_Conv3d_HardSwish_GroupNorm_Mean.py)

## Pipeline

| Stage | Source and schedule |
|---|---|
| Convolution | Bias-free, guarded direct `contraction.tf32_mma [216]` on original NCDHW input and weight layouts. The stage carries the `a100-tf32-mma/v1` budget and ordered fallback. |
| Shift | Read the first activated word of each group. Use the exact output-fold mapping. |
| Moments | Owners `(group, channel-within-group, depth, width)` fold height in order. Each load applies bias and the pinned CUDA HardSwish before accumulating shifted first and second moments. Use index narrowing, an unroll hint and tiled output-fold mapping. |
| Combine | Fold depth while retaining the channel and width axes. Use the same registered reduction passes. |
| Group statistics | Fold the four channels and width. Compute shifted group mean and `sqrt(variance + eps)`. |
| Channel output | Fold width using the shared first moment. Reconstruct the channel mean and apply the group's normalization and learned affine parameters, then store one word per active channel. |

HardSwish rounds the shift, multiplication by the clamped gate, and
multiplication by the rounded reciprocal `0x3e2aaaab` separately. The shared
moment source computes it during its read of the convolution workspace.
The package's caller check requires the covered channel count to equal the
number of active groups times channels per group. It checks that both the
convolution prefix and the requested output prefix satisfy that count.
[Workload](workload.py) ·
[PyTorch CUDA HardSwish](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/ActivationHardswishKernel.cu)

## Error bound

In the real Model, every position in a channel uses the same group mean,
group scale, affine weight and affine bias. Linearity of the spatial mean
moves the affine normalization onto the channel mean. The package proves
this identity and bounds FP32 regrouping using the rounded first moments
along the height, depth and width axes. The group's shifted moments give
separate bounds for its mean and scale. The final output bound adds the
TF32 and HardSwish input transport, the channel and group moment rounding,
epsilon transport and final affine rounding. The certificate evaluates these
premises for every original group and channel.
[Proof](../../../../src/policies/kernelbench_l2_27/ChainPolicy.v) · Certificate

## Original-size results

#27 wins against the faster pinned baseline in both scopes. Each seed uses
two rounds of twenty interleaved samples with five warmups on A100 GPU 1.

| Seed | KDSL events ms | Eager events ms | Compile events ms | KDSL graph ms | Compile graph ms | Events / graph speedup |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 4.1103 | 9.9953 | 7.1209 | 4.0837 | 6.9893 | 1.732× / 1.712× |
| 20261154 | 4.1021 | 9.9876 | 7.1132 | 4.0817 | 6.9914 | 1.734× / 1.713× |

Both seeds pass the pinned eager `atol=rtol=1e-4` check on all 16,384 outputs.
The maximum absolute difference is `4.24e-6`. Each run checks all 179,126,272
active convolution words against the declared TF32 source envelope, with 96
additional exact integer checks per seed. Every subsequent word matches the
independent FP32 trace. The full, partial and zero callers check inactive
words, input and parameter words and every guard. The full caller checks a
poisoned graph replay and the output after timing. The initial
output-only orientation is included as development evidence.

The exact-real certificate bounds every output. Its maximum bound relative
to `1e-4 + 1e-4 |exact|` is 393.45× and 392.99× across the two seeds.
The observed errors relative to that tolerance reach 2.874× and 2.873×.
The largest observed error is below 0.008 of its bound. Eager and compile
use the pinned PyTorch TF32 settings.
Original records and certificate

## Checks

Twelve modeled callers match the complete ordered source bytes and the
independent words. Twelve compact native callers cover ordinary input,
rounding ties, zero, special-value fallback, and full, partial and zero
activity. The same callers pass memcheck, racecheck and synccheck. The
compact host oracle uses NumPy for FP32 square root. An exact midpoint
comparison records the adjacent-word CPU Torch discrepancy and confirms the
CUDA and NumPy word. The two host oracles agree for all modeled fixture
words. Original-capacity checks accept four callers and refuse eight
invalid scalar, alignment and alias cases. Validation

The proof build, extraction, no-admit and layer checks pass. The full
assumption audit closes 16,862 strict and 10 division statements and
verifies the exact reviewed dependency sets for 3,143 numerical constants
and 62 hardware results. All 50 Level 2 local tests and five TF32 pipeline
API tests pass. The shared source generator reproduces the historical #17,
#23, #52, #60 and #79 stage sources, contracts and requests byte for byte.
Raw evidence and digests

## Reproduce

Use the pinned toolchain, a torch-enabled Python and the fetched upstream
file in `LEVEL2`.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE="$PWD/OUT/compiler/public-native/source_core"
export CUDA_VISIBLE_DEVICES=1 OMP_NUM_THREADS=8
PY=/path/to/torch-enabled/python
for seed in 20261026 20261154; do
  "$PY" -I -B bench/problems/kernelbench_l2_27/experiment.py \
    --upstream LEVEL2 --output OUT/original --seed "$seed" --graph-timing
done
"$PY" -I -B bench/problems/kernelbench_l2_27/small.py --output OUT/modeled
"$PY" -I -B bench/problems/kernelbench_l2_27/small.py --callers --output OUT/callers
"$PY" -I -B bench/problems/kernelbench_l2_27/small.py --native --output OUT/native
```

The native runners take `/tmp/kcert-gpu.lock`. The compact
sanitizer runs reuse the checked native receipt.

```sh
for mode in memcheck racecheck synccheck; do
  compute-sanitizer --tool "$mode" --launch-timeout 120 \
    --target-processes application-only --error-exitcode 86 \
    "$PY" -I -B bench/problems/kernelbench_l2_27/small.py --native \
    --reuse-native OUT/native --output "OUT/$mode"
done
```
