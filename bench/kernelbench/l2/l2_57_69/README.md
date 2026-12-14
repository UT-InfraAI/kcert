# Level 2 #57 and #69 · Conv2d with ReLU and HardSwish

Both pinned KernelBench Models use biased, unpadded 3×3 Conv2d from 8 to
64 channels on a `[128,8,128,128]` FP32 input. #57 applies ReLU, then
evaluates its explicit HardSwish expression. #69 invokes native PyTorch
HardSwish, then applies ReLU.
[Pinned #57 Model](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/57_Conv2d_ReLU_HardSwish.py) ·
[Pinned #69 Model](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/69_Conv2d_HardSwish_ReLU.py)

The CUDA implementations have different FP32 operation order. In #57,
PyTorch implements scalar `/6` with a multiply by the rounded reciprocal
`0x3e2aaaab`. The Model first computes ReLU, adds 3, multiplies by that
reciprocal, clamps to [0,1], then multiplies by the ReLU result. In #69,
native HardSwish clamps `x+3` to [0,6], multiplies by `x`, then multiplies
by the same reciprocal before the Model's ReLU. Ordered comparisons keep
NaNs in the activation result, with NaN payloads compared by class in
native validation. ReLU selects positive zero when the input is at most
positive zero. A CUDA scalar probe matched both graphs on 1,048,626 words
including both signed zeros, subnormals, infinities, NaNs, clamp boundaries
and overflow. Substituting tensor division gave 15,888 mismatches for #57
and 258,419 mismatches for native HardSwish before #69's ReLU.
[PyTorch scalar division](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/BinaryDivTrueKernel.cu) ·
[PyTorch HardSwish](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/ActivationHardswishKernel.cu) ·
[PyTorch threshold](https://github.com/pytorch/pytorch/blob/70d99e998b4955e0049d13a98d77ae1b14db1f45/aten/src/ATen/native/cuda/ActivationThresholdKernel.cu) ·
Probe

Each problem uses `contraction.ordered_fp32_conv_epilogue
[64,64,40,16,64,2,1]`, the spill-free tile previously selected for #71.
The admitted source adds the readonly channel bias to the ordered dot
accumulator, evaluates one of the two fixed scalar graphs, then publishes
one guarded final word. The pipeline uses input, weight, bias and output
allocations. [Workload](workload.py) ·
[Pass and proof](../../../../src/forms/ordered_conv_epilogue/README.md)

## Original-size results

#57 and #69 win on both seeds and in both timing scopes. #69's graph medians
are only 0.1–0.3% faster than compile, but every measured ratio is above 1.0×,
which is the campaign's win rule (user decision, 2026-11-04). Measurements
use A100 GPU 1 with two rounds of twenty interleaved samples and five warmups
per round. Each speedup uses the faster pinned baseline for its scope.

| Problem | Seed | KDSL events ms | Eager events ms | Compile events ms | KDSL graph ms | Compile graph ms | Speedup events / graph |
|---|---:|---:|---:|---:|---:|---:|---:|
| 57 | 20261026 | 1.4008 | 6.6273 | 1.6589 | 1.3793 | 1.4131 | 1.184× / 1.024× |
| 57 | 20261154 | 1.3962 | 6.6340 | 1.6394 | 1.3783 | 1.4131 | 1.174× / 1.025× |
| 69 | 20261026 | 1.4397 | 4.5030 | 1.6461 | 1.4275 | 1.4321 | 1.143× / 1.003× |
| 69 | 20261154 | 1.4413 | 4.5066 | 1.6558 | 1.4254 | 1.4275 | 1.149× / 1.001× |

Each run matches all 130,056,192 ordered FP32 source words and passes the
pinned eager comparison at `atol=rtol=1e-4`. The maximum absolute difference
from eager is below `7.75e-7`. Validation includes partial and zero activity,
inactive words, 4 KiB guards, input and parameter preservation, poisoned graph
replay and output after timing. The compiled Model determines the faster
baseline on all four runs. Its graph output has 1.25 million words outside
the pinned eager tolerance in each run. Original records

The #69 screen compares six exact registered requests on the same original
inputs and checks every output word before and after timing. The selected
tile takes 1.423 ms graph in the screen, compared with 1.465 and 1.501 ms for
the two other spill-free tiles. Three smaller-K alternatives spill and take
18.78–20.10 ms. The selected tile uses 72 registers per thread, 42,528 bytes
of static shared memory and zero stack bytes in each original run.
Tile screen and check summaries

## Checks

The integer-rational oracle checks 20 modeled callers on the original and
mapped source and 120 native callers across shifted-tail and production-tile
fixtures. They cover both signed zeros at the activation input, subnormals,
infinities, NaNs, clamp boundaries and the partial K window. Native runs
include pointer residues 0 and 4, partial and zero activity, inactive words,
inputs and guards. Memcheck, racecheck and synccheck pass for both recipes at
full, partial and zero activity. The eight API tests cover replay, rejection
of changed scalar operations or literals, and the readonly, separated
single-store boundary. Checks

The final compiler reproduces nine historical ordered convolution and
LeakyReLU emissions and two GEMM emissions byte for byte. The proof build,
extraction, layer and zero-admit checks pass. The complete per-module audit
closes 16,862 strict and 10 division statements without axioms and verifies
the reviewed dependency sets for 3,012 numerical constants and 62 hardware
results. Raw evidence and digests

## Reproduction

With the pinned toolchain active and both upstream files in `LEVEL2`,
reproduce with a torch-enabled Python and an isolated compiler build.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE=OUT/compiler/public-native/source_core
export CUDA_VISIBLE_DEVICES=1
PY=/path/to/torch-enabled/python
"$PY" -I -B bench/problems/kernelbench_l2_57_69/small.py --native --output OUT/native
"$PY" -I -B bench/problems/kernelbench_l2_57_69/experiment.py --upstream LEVEL2 \
  --output OUT/original --problem 57 --label l2-57 --seed 20261026 --graph-timing
```

Repeat the original runner with problems 57 and 69 and seeds 20261026 and
20261154. Choose a distinct label for each problem. The runners take
`/tmp/kcert-gpu.lock`.
## Checked single-stage direct TF32 experiment

The optional `--direct-tf32` path combines the unpadded NCHW convolution and the original pointwise sequence in one Hopper MMA kernel. It consumes the original input and weights without a pack launch and checks 16-byte caller alignment and operand bounds before launch. The scalar pointwise order remains activation-specific. The existing ordered FP32 path remains the default.

Both original seeds were replayed with both Torch TF32 flags enabled on Vista job `1173564`, node `gh200-node`. The direct kernels use 164 / 166 registers for #57 / #69 and 24,840 bytes of shared memory. They have zero stack and local bytes and no LDL/STL or operand-vote instructions. The existing FP32 control uses 80 registers and 42,528 bytes of shared memory.

| Level 2 | Ordered FP32 graph ms | Direct TF32 graph ms | Fastest matched Torch graph ms in direct trial |
| --- | ---: | ---: | ---: |
| #57 | 0.718864 / 0.721312 | 0.743648 / 0.746912 | 0.716112 / 0.720640 |
| #69 | 0.724448 / 0.728592 | 0.796000 / 0.794288 | 0.722112 / 0.722544 |

The direct path passes the loose tolerance on both seeds for each model. The ordered control passes all three accuracy checks. The fixture, caller, timing and after-timing checks and physical cubins are recorded in the Vista evidence.
