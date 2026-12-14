# KernelBench Level 2 #66

**Two-seed win, certified to evaluator tolerance.** The original training
model applies a biased linear layer with a 16,384-wide contraction, dropout
with probability 0.2 and a row softmax. The checked pipeline uses four split
TF32 GEMM slices, an ordered FP32 join, an exact Philox dropout stage and the
existing ordered softmax folds. The timed forward includes the CUDA generator
reservation and all eight kernel launches.

| Seed | Events ms, KDSL / faster baseline | Events speedup | Graph ms, KDSL / faster baseline | Graph speedup | Real bound / tol | Real error / tol |
|---:|---:|---:|---:|---:|---:|---:|
| 20261026 | 2.540 / 4.832 | 1.903× | 2.558 / 4.851 | 1.896× | 0.6820 | 0.000259 |
| 20261154 | 2.568 / 4.878 | 1.900× | 2.556 / 4.846 | 1.896× | 0.8460 | 0.000361 |

The timings compare with pinned eager and warmed
`torch.compile(fullgraph=True)`, in two rounds of 20 shuffled samples after
five warmups per round. The compiled outputs exceed pinned eager tolerance
on 5,161 and 5,111 words in the two matched
seed checks. Both compiled timing baselines remain in the comparison.

## Philox and proof

The default CUDA generator reserves 12 positions per original call. The
shared adapter binds the reserved
seed and offset to two aligned 64-bit storage words on the current stream.
The generated [mask stage](mask.py) computes the same vec4 subsequence,
draw, lane and 10 integer rounds using admitted primitive operations. It
preserves the original FP32 bias, multiply by the mask and multiply by
1.25 order. [Pinned CUDA dropout](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/Dropout.cu)

The subsequence count and the reservation follow the pinned launch rule for the
current device's SM count and resident threads per SM
([philox.py](../l2_dropout/philox.py)): 221,184 and 12 on
the A100, 270,336 and 8 on the GH200. The runner builds the mask stage for the
device it runs on and checks the reservation, the next draw and the output
against pinned eager there.

[PhiloxPolicy.v](../../../../src/policies/kernelbench_l2_dropout66/PhiloxPolicy.v) proves the vec4 indexing, offset progression,
known-answer integer Philox vector and nearest-even integer mask cutoff in
the top uint32 binade. The independent [NumPy trace](reference.py) derives
each mask using the FP32 uniform comparison and evaluates each ordered FP32
downstream fold. [ChainPolicy.v](../../../../src/policies/kernelbench_l2_dropout66/ChainPolicy.v) carries the split contraction
bound through the bias and both dropout products into the stable softmax.
The certificate evaluator checks every split partial
against the native ideal envelope and checks every output against the
composed real bound.

## Validation

experiment.py checks 8,388,608 split partial words per seed,
every ordered join, dropout and softmax word, both allocation guards for every
buffer and unchanged input and parameter bytes before and after timing.
Two graph replays per seed check the reserved offset, the candidate output
against pinned eager, and every word of the next 16,384-word RNG draw.
The compact checks compare independent ordered sources and candidate
bytes in the model, check full, partial and zero native calls, and run all
native cases in memcheck, racecheck and synccheck. The proof, exact assumption
and static audits and 50 Level 2 regressions pass.

Evidence manifest

## Reproduce

Fetch pinned #66 into `UPSTREAM` with the revision and digest in
[upstream.py](../common/upstream.py). Use the repository's
pinned A100 toolchain, public native compiler and PyTorch build. Set
`KCERT_SOURCE_CORE`, `CUDA_HOME` and `CUDA_VISIBLE_DEVICES=1`.

```sh
make -j8 proof
package=bench/problems/kernelbench_l2_dropout66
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

## Strict FP32 GEMM route (`--fp32`, `--fp32-tile`)

Opt-in route for the PyTorch-default evaluation cell, where every GEMM of a plan must be strict FP32 (no TF32, no
split-TF32). `--fp32` (default tile `64 64 8 32 32 4 4`, #68's tile at this shape) or `--fp32-tile BM BN BK WM WN LM BLOCKS`
replaces the split-TF32 contraction by the one ordered-FP32 GEMM of `contraction.ordered_fp32_tiles`, the stage
`kernelbench_l2_gemm` builds for its 30 chains ([routes](../common/fp32_route.py)). The unsplit GEMM replaces the split-K `partials` stage and the ordered join (no split-K: ordered FP32 forbids reassociating K); the Philox mask and softmax stages are unchanged and the CUDA generator reservation is still part of the timed forward.
Without either flag the runner builds exactly the pipeline described above (pinned by
`test/local/test_l2_fp32_gemm_routes.py`). `--fp32` without a tile keeps its earlier meaning.

Checks on this route (at least those of the split route): the published GEMM words bitwise against the independent C++
ordered-FMA oracle (`kernelbench_l2_gemm/oracle.py`; one fma per increasing K from +0), every later word bitwise against
the ordered FP32 trace, and the pinned allclose against eager; the split-K certificate does not apply and is not
evaluated. This runner has no `--full-checks`/`--graph-timing` flags: it always runs the complete checks and times
events and CUDA graphs.

```sh
CUDA_VISIBLE_DEVICES=1 python -I -B bench/problems/kernelbench_l2_dropout66/experiment.py \
  --upstream UPSTREAM --seed 20261026 --fp32-tile 128 128 8 64 64 4 2 --output OUT/66-fp32
```

Repeat for seed 20261154.

## GH200 source-ordered softmax tail

`compare_stable_row.py` pairs the original five-stage software softmax
with one checked row launch. Both arms keep the same materialized direct
RNE GEMM, Philox reserve and bias/mask/scale kernel. The replacement reads
`dropped` and writes `out`. It preserves the source’s 256 strided leaves,
their ordered final folds, software exponential, and rounded division.
The checked row launch uses 128 CTAs, 256 threads per CTA and 66,564 bytes
of dynamic shared memory. The controller can omit the four checked dead
softmax scratch views from the replacement launch.

Use a sealed compiler and the pinned GH200 environment. The first command
replays and assembles the launch sequence without a device. The second runs
both original seeds and verifies the exact dropout and output words, partial
and zero tail activity, inactive writes, guards, counter advancement, and
the next 16,384 RNG draws before qualifying the timings.

```sh
python3 -B -m bench.problems.kernelbench_l2_dropout66.compare_stable_row \
  "$SOURCE_CORE" "$OUT/preflight" --compile-only
python3 -B -m bench.problems.kernelbench_l2_dropout66.compare_stable_row \
  "$SOURCE_CORE" "$OUT/originals" --upstream "$UPSTREAM"
```

The run records eager and compiled Torch event and graph samples. It
also reports whether Inductor advances the source generator and matches
the subsequent random draws. The KCert timers cover the bound launches
and source Philox reservation. Validation runs outside those timers.
