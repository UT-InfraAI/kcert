# KernelBench Level 2 #83

**Resident fast-path win with an explicit finite-input witness.** The pinned
training model applies Conv3d, GroupNorm, minimum with positive zero, clamp
to `[0,1]`, then dropout with probability 0.2. Every finite normalized
value becomes zero before dropout. The verified fill writes positive zero
to the full original output. The PyTorch default CUDA generator still
reserves the original 500 Philox draws per subsequence per forward.

| Seed | Events ms, fill / faster baseline | Events speedup | Graph ms, fill / faster baseline | Graph speedup |
|---:|---:|---:|---:|---:|
| 20261026 | 0.292 / 3.512 | 12.04× | 0.253 / 3.322 | 13.11× |
| 20261154 | 0.290 / 3.521 | 12.13× | 0.257 / 3.325 | 12.94× |

The scope is the fixed resident inference caller used for Level 2 timing.
Binding runs the pinned Conv3d and GroupNorm once and checks that all
110,215,168 normalized words are finite in the expected contiguous
FP32 layout. The measured binding check takes 186–190 ms and is separate
from the repeated-forward timings. The input and model parameters are
immutable across these measurements. The checker refuses a missing finite
premise. The result applies to bound resident calls without autograd. A
different input or model requires a fresh binding check.

## Proof and validation

- [ChainPolicy.v](../../../../src/policies/kernelbench_l2_dropout/ChainPolicy.v) proves the exact real tail is zero for
  every normalized value and mask, the original geometry reserves
  500 Philox positions, and the output and generator observation equals
  the zero-fill observation. Native checks separately verify every FP32
  result word, including the positive sign of zero.
- [workload.py](workload.py) uses the existing `loop.parallelize` and
  `loop.vectorize` passes. philox.cpp reserves the same
  default-generator range as the pinned operator under the generator
  mutex. The adapter uses the capture-aware `philox_cuda_state` API.
  [Pinned CUDA dropout](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/Dropout.cu)
  [Pinned CUDA generator](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/cuda/CUDAGeneratorImpl.cpp)
  The reservation follows the pinned launch rule for the current device's
  SM count and resident threads per SM: 500 on the A100, which
  the proof states, and 408 on the GH200, which the runner checks against
  pinned eager on the device.
- experiment.py checks all output words, both allocation
  guards, and the next 16,384 random words before and after timing. It
  compares the generator offset and next draw on two replays with
  different initial offsets and hashes every input and parameter before
  and after the sweep. The event baseline uses the unchanged pinned
  eager model. The eager graph control puts the same immutable zero
  scalar on the device before capture. The warmed fullgraph compiler is
  the faster baseline in both scopes on both seeds. Timings use two
  rounds of 20 interleaved samples and five warmups per round.
- small.py checks four accepted and five refused
  original-capacity callers, eight full/partial/zero modeled callers,
  and eight compact native callers in plain, memcheck, racecheck and
  synccheck modes. The full proof and exact assumption audits, static
  checks, and 50 local Level 2 regressions pass.

Evidence manifest

## Reproduce

Fetch pinned problem #83 into `UPSTREAM` using
[upstream.py](../common/upstream.py) for the revision and digest.
Use the repository's A100 toolchain and pinned PyTorch revision. Set
`KCERT_SOURCE_CORE` to the public native compiler and select physical GPU 1
with `CUDA_VISIBLE_DEVICES=1`. Keep `CUDA_HOME` set for the generator shim.

```sh
make -j8 proof
package=bench/problems/kernelbench_l2_dropout
for seed in 20261026 20261154; do
  python -I -B "$package/experiment.py" --upstream UPSTREAM --seed "$seed" --output "OUT/original-$seed"
done
for mode in callers modeled native; do
  python -I -B "$package/small.py" --mode "$mode" --output "OUT/$mode"
done
for tool in memcheck racecheck synccheck; do
  compute-sanitizer --tool "$tool" --launch-timeout 120 --target-processes application-only --error-exitcode 86 \
    python -I -B "$package/small.py" --mode native --output "OUT/$tool" \
    --reuse-native OUT/native/construction/native/pipeline.json
done
```
