# Strict FP32 square root

The source compiler accepts `math.sqrt` with one FP32 operand and one FP32
result, nearest-even rounding and empty fast-math flags. FP16, FP64, nonempty
flags, explicit rounding overrides and mismatched operand types are refused.

```mlir
%root = math.sqrt %value : f32
```

The [integer computation](../src/spec/ir/FloatingUnary.v) decodes raw bits, computes
the integer square root and remainder location, then rounds once. Every valid
input has a valid result. Positive subnormals retain gradual underflow; both
zero signs are preserved; positive infinity remains infinite. Negative nonzero
values, negative infinity and NaN inputs produce arithmetic NaNs. The
deterministic model chooses its usual canonical NaN. The existing arithmetic
result relation permits native NaN payload differences only in output cells
identified by shared source provenance. Input, inactive output and unrelated
bytes remain exact.

The [reference bridge](../src/spec/numerics/FloatingSqrt.v) proves correspondence
with Flocq `Bsqrt` for all valid representations and all internal rounding
modes, including special values. Its correctness theorem also gives the rounded
real result, finite classification and sign. Only FP32 nearest-even has a
public A100 capability. The executable computation, totality, congruence,
normalized decoder and printer-selector proofs have zero global axioms. The
separate real-reference bridge uses exactly the four existing
[reviewed mathematical foundations](FLOATING_FOUNDATIONS.md). No new axiom or
compiler/device correspondence assumption is added.

## Native instruction selection

The checked normalized printer emits
`llvm.call_intrinsic "llvm.nvvm.sqrt.rn.f"` for this exact admitted source shape.
Its selector theorem proves that the selected operation decodes to FP32
nearest-even `ComputeSqrt`. The pinned backend lowers that intrinsic to
`sqrt.rn.f32` without `.ftz`. This matches the rounded instruction and gradual
underflow described by the [NVIDIA PTX sqrt specification](https://docs.nvidia.com/cuda/archive/12.3.0/parallel-thread-execution/index.html#floating-point-instructions-sqrt).

Ordinary `math.sqrt` lowering in the pinned backend selects `__nv_sqrtf`, which
contains `sqrt.approx.f32`. The direct intrinsic is required for strict source
semantics. The native PTX validator still rejects approximate arithmetic; no
relaxed backend policy or hardware exponential operation is registered here.
External parser, intrinsic, backend and physical instruction correspondence
remain explicit acceptance premises. Native edge comparisons support those
premises without proving physical hardware behavior.

## Reproduce the checks

```sh
make proof -j4
make floating-sqrt-regression
python3 src/extract/build_public.py
python3 src/extract/build_public.py --backend native
python3 test/compiler/test_fp32_sqrt_source_api.py
KCERT_AUDIT_JOBS=2 python3 ci/check_assumptions.py
CUDA_VISIBLE_DEVICES=1 python3 test/differential/fp32_sqrt_source_conformance.py \
  --output outputs/fp32-sqrt-native
```

The native runner targets the authorized GPU UUID and acquires the shared outer
GPU lock before module verification, allocation and execution. Set `TMPDIR` to
a writable local directory if the activated CUDA tools require it.

The tests use an independent integer rounding oracle. They check a pointwise
runtime array before and after registered mapping, and the small
LayerNorm source.
They cover zero work, partial counts, complete caller buffers, guards, all four
natural pointer residues, fresh-process replay and refusal cases. Pointwise
cases include signed zero, subnormals, infinities, NaNs and random raw FP32
words. The LayerNorm native cases use finite inputs and nondefault affine
parameters, with exact complete byte comparison.

The whole LayerNorm arithmetic-observation descriptor remains unsupported.
Its native finite checks therefore require exact bytes rather than relaxing
any output NaNs. This source coverage does not complete the original large
LayerNorm kernel, which also requires a numerically valid source reduction algorithm.

See the implementation report
for pinned source provenance, audit results and native evidence.
