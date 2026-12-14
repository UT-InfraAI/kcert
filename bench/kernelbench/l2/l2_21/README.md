# KernelBench Level 2 #21

**Parity, certified to the proved bound.** The pinned Model uses
a strict FP32 Conv2d followed by its convolution bias, an additional learned
channel bias, a learned channel scale, sigmoid and affine GroupNorm.

| Seed | Events ms, KDSL / faster baseline | Events speedup | Graph ms, KDSL / faster baseline | Graph speedup | Real bound / tol | Real error / tol |
|---:|---:|---:|---:|---:|---:|---:|
| 20261026 | 5.435 / 5.423 | 0.998× | 5.419 / 5.165 | 0.953× | 8.1903 | 0.03562 |
| 20261154 | 5.378 / 5.403 | 1.005× | 5.367 / 5.177 | 0.965× | 8.0562 | 0.02964 |

The baseline is the faster of pinned eager and warmed fullgraph PyTorch
in each scope. The compiled result exceeds eager tolerance and remains
in the timing comparison. The matching runs use two rounds of 20 shuffled
samples after five warmups per round.

## Schedule

The admitted direct convolution tile is `[32,64,40,16,64,2,1]`.
The selected pipeline samples one activated word per group for the shift,
recomputes the ordered bias, scale and sigmoid words in the moments fold,
then recomputes them again while writing the normalized output. The
moments fold uses a 128-thread block with unroll 4. The output uses a
128-thread block and a four-word vector mapping. This removes the
full intermediate sigmoid allocation and its write while preserving
the ordered arithmetic.

The standalone sigmoid schedule took about 6.09 ms on graphs across
its two complete runs. The first fused screen cut graph time to 5.56 ms.
The matched tail-only launch sweep reduced the fused tail from 2.839 to
2.619 ms with every tail word unchanged. The three-component guarded TF32
screen passed eager tolerance and took 8.10 ms on graphs. Its packing and
contraction cost more than the selected strict path.

## Proof and validation

[ChainPolicy.v](../../../../src/policies/kernelbench_l2_21/ChainPolicy.v) proves the real moment partition and composes
the strict FMA contraction, both bias additions, learned scale, declared
sigmoid and affine GroupNorm transports. certificate.py
evaluates every output bound against the exact real Model. Both original
seeds compare all 264,257,536 convolution words with the independent ordered
FP32 source and check each shift, partial moment, denominator and output
word. Full, partial and zero callers check inactive words, unchanged
inputs, guards and poisoned graph replay before and after timing.

small.py checks original-capacity scalar and buffer refusals,
12 compact modeled callers, and the same 12 compact native cases under
plain execution, memcheck, racecheck and synccheck. The full proof, exact
assumption and static audits and 50 local Level 2 tests pass. Adding
read-only inputs to the shared pure transform generator preserves the
existing #27, #60, #67 and #73 sources, contracts and schedules byte-for-byte.

Evidence manifest

## Reproduce

Fetch the pinned #21 Model using
[upstream.py](../common/upstream.py) and use the pinned A100
toolchain, public compiler and PyTorch. Set `KCERT_SOURCE_CORE` and
`CUDA_VISIBLE_DEVICES=1`.

```sh
make -j8 proof
package=bench/problems/kernelbench_l2_21
for seed in 20261026 20261154; do
  python -I -B "$package/experiment.py" --upstream UPSTREAM --output OUT/original \
    --fused --moment-unroll 4 --out-block 128 --seed "$seed" --label "original-21-$seed" --graph-timing
done
for mode in callers modeled native; do
  python -I -B "$package/small.py" --fused --moment-unroll 4 --out-block 128 --mode "$mode" --output "OUT/$mode"
done
for tool in memcheck racecheck synccheck; do
  compute-sanitizer --tool "$tool" --launch-timeout 1800 --target-processes application-only --error-exitcode 86 \
    python -I -B "$package/small.py" --fused --moment-unroll 4 --out-block 128 --mode native \
    --reuse-native OUT/native/construction/native/pipeline.json --output "OUT/$tool"
done
```
