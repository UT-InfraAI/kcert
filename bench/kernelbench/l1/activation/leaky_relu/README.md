# KernelBench Level 1 #20: FP32 LeakyReLU

The pinned upstream shape is `4096 x 393216`, or 1,610,612,736 elements.
The default negative slope rounds to FP32 bits `0x3c23d70a`.
The source and license retain revision
`423217d9fda91e0c2d67e4a43bf62f96f6d104f1` and their SHA-256 hashes.
The study starts at compiler revision `2cedb54ddc6ccffe9575a6bf80a9d660127fc69b`.
Track the full assignment in [issue #59](https://github.com/ut-infraai/kcert/issues/59).

## Source and correspondence

The serial [MLIR](source.mlir) computes each element in this order:

```text
nonpositive = ordered(x <= +0)
scaled = round_to_nearest_even_f32(x * slope)
output = nonpositive ? scaled : x
```

The source retains both branches. The product has no fast-math flags and does
not flush subnormals. Each positive finite input passes through unchanged.
Each negative finite input gets one rounded multiplication. The fixture includes
`-1.25`, whose product with the pinned slope lies exactly halfway between two
FP32 values. Nearest-even selects raw bits `0xbc4ccccc`. The second activation
also checks subnormal halfway products at coefficient 0.125. Positive infinity
passes through; negative infinity stays negative infinity. Both signed zeros
retain their sign. Ordered comparison is false for any NaN, so this MLIR
transports its input NaN bits, including signaling state and payload.

PyTorch's CUDA implementation uses `x > 0` to choose transport or multiplication.
These definitions agree for all non-NaN FP32 values at this positive slope.
PyTorch does not specify NaN payload bits for this operation; its implementation
can quiet a signaling NaN. Upstream comparisons therefore check NaN class and
exact non-NaN bits. Compiler model/candidate checks retain exact source bits.
The small native suite also requires exact NaN transport from our binary.
Upstream exceptional checks
pass exact non-NaN bits and NaN class for eager and compiled PyTorch. Sixteen
observed NaN results are canonicalized where the MLIR transports payload bits.
See the [PyTorch CUDA source](https://github.com/pytorch/pytorch/blob/v2.11.0/aten/src/ATen/native/cuda/ActivationLeakyReluKernel.cu).

The compiler's numerical policy stays `exact`. The shared native observation
descriptor permits alternative NaN encodings in active arithmetic-selection
outputs. That finite comparison descriptor does not weaken modeled refinement
or prove universal backend correspondence. This package's independent LeakyReLU
checks are stricter: all output bits must match the source oracle.

Contiguous tensors flatten with `i = row * 393216 + column`.
The input and output are separate identity rank-one views. Their original
alignment is four bytes; vectorization retains this condition through actual
address guards and scalar fallback. The count can range from zero to capacity.
Every input byte is initialized; output bytes need no initial reads. The source
preserves input bytes, inactive output, allocation tails, and other allocations.

## Workload data

The checked-in fixture has capacity 64 and covers both signs, signed zeros,
subnormals, infinities, and distinct quiet/signaling NaN encodings.
[workload.py](workload.py) generates the original-capacity source, contract, and
compact zero-active witness. That witness proves nonempty caller data; it does
not execute the full serial workload. Its contract retains the full active range.
The benchmark separately generates seeded upstream-style uniform nonnegative
inputs and a mixed-sign distribution at the original shape.

The independent bit oracle uses exact binary64 products of two FP32
significands, followed by one FP32 rounding. Model comparisons cover complete
small allocations. Large comparisons must cover every active element, input
preservation, inactive output and tails; bounded windows alone supply no
full-workload equality claim.

## Run

Use the pinned [toolchain](../../../../../docs/REPRODUCTION_GUIDE.md#environment).
From the repository root:

```sh
python3 bench/problems/kernelbench_leaky_relu/preflight.py
python3 bench/problems/kernelbench_leaky_relu/preflight.py --full
python3 test/compiler/test_floating_literals_source_api.py
```

Shared dependencies are [exact literals, #63](https://github.com/ut-infraai/kcert/issues/63)
and [arithmetic selections, #65](https://github.com/ut-infraai/kcert/issues/65).
Existing `loop.parallelize/v1` and `loop.vectorize/v1` accept the body.
The study plan fixes validation and measurement.

## Completed study

The study report selects registered
mapping plus width-four transport at grid 393216 / block 1024. Fresh original-shape
confirmation measures 7.599 ms nonnegative and 7.575 ms mixed, with 80 event and
host samples per implementation. Complete original-shape, tail and exceptional
checks pass. The latency graph compares
optimization checkpoints with matched PyTorch eager and compiled references.
Shared support is merged in core.
