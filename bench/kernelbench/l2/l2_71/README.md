# Level 2 #71 · Conv2d, divide, LeakyReLU

The pinned KernelBench Model applies unpadded 3×3 Conv2d from 8 to 64 channels
to a `[128,8,128,128]` FP32 input. It adds the convolution bias, divides by 2,
and uses LeakyReLU with slope 0.01. The input and parameter generation follow
the Level 2 harness. Both pinned eager and warmed `torch.compile(fullgraph=True)`
are timed and the faster median determines the ratio in each scope.
[Pinned Model](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/71_Conv2d_Divide_LeakyReLU.py)

The package's exact source adds the channel bias to the ordered FP32 dot result,
then evaluates division and LeakyReLU before its one output store. Its registered
schedule is `contraction.ordered_fp32_conv_epilogue [64,64,40,16,64,2,1]`.
The resident pipeline has one stage and needs only input, weight, bias and output
allocations. [Workload](workload.py) · [Pass and proof](../../../../src/forms/ordered_conv_epilogue/README.md)

Both original seeds are wins on A100 GPU 1 with two rounds of twenty
interleaved samples and five warmups per round. The two comparison scopes
measure the complete resident Model and the captured CUDA graph.

| Seed | KDSL events ms | Eager events ms | Compile events ms | KDSL graph ms | Compile graph ms | Speedup events / graph |
|---|---:|---:|---:|---:|---:|---:|
| 20261026 | 1.2575 | 4.4856 | 1.6430 | 1.2370 | 1.4203 | 1.307× / 1.148× |
| 20261154 | 1.2728 | 4.5138 | 1.6666 | 1.2554 | 1.4264 | 1.309× / 1.136× |

Every active output matches the independent ordered FP32 source word. Both
seeds pass the pinned eager comparison at `atol=rtol=1e-4`, with maximum
absolute differences below `4.18e-7`. The compiled Model sets the faster
baseline despite 541,903 and 540,610 graph outputs outside the eager tolerance.
Validation also covers partial and zero activity, inactive words, inputs and
parameters, guards, poisoned graph replay and the result after timing.
Original records

The initial resource screen found severe spilling with the inherited `64×128×24`
tile. The selected `64×64×40` tile uses 72 registers with zero stack bytes. In a
one-round development comparison, the split pipeline took 1.869 ms and the
unverified final-store edit took 1.269 ms. The compiled baseline took 1.555 ms.
The two other stack-free tiles took 1.641 and 2.024 ms with the same fusion.
All 130,056,192 words of the prototype agreed with the split output and passed
the pinned eager comparison. Partial and zero activity, poisoned graph replay,
guards, inputs and post-timing output passed. Prototype

The initial prototype launcher freed its ctypes pointer cells too early and
failed before timing. The corrected launcher retains those cells. The raw
development archive includes the first launch log and all measured trials.
Development summary · Archive manifest

The independent rational oracle checks 12 modeled callers on both the original
and mapped source and 140 native callers across four geometries. These cover
shifted column tiles, partial K windows, pointer residues 0 and 4, signed zeros,
subnormals, infinities, NaNs, divisor 3 and 3D windows. The legacy comparison
matches seven convolution and two GEMM emissions byte for byte. The selected
stage replays from its registered request. Memcheck, racecheck and synccheck
pass at full, partial and zero activity on both tested sanitizer geometries
with zero errors or warnings. The proof build, extraction, layer and zero-admit
checks pass. The per-module assumption audit closes 16,855 strict statements
and 10 division statements with zero axioms and verifies the reviewed numerical
and hardware dependency sets. Checks

With the pinned toolchain active and the upstream file in `LEVEL2`, reproduce
with a torch-enabled Python and an isolated compiler build.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE=OUT/compiler/public-native/source_core
export CUDA_VISIBLE_DEVICES=1
PY=/path/to/torch-enabled/python
"$PY" -I -B bench/problems/kernelbench_l2_71/small.py --native --output OUT/native
"$PY" -I -B bench/problems/kernelbench_l2_71/experiment.py --upstream LEVEL2 --output OUT/original \
  --seed 20261026 --graph-timing
```

Repeat with seed `20261154`. The runners take `/tmp/kcert-gpu.lock`.
