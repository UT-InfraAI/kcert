# Serial FP32 ReLU baseline

Date: 2026-10-07.

This package supplies a serial source for the generic compiler workflow.
The source uses one GPU block and one GPU thread.
It has a static capacity of 256 elements and an active length from zero through 256.

The [source MLIR](source.mlir) defines the behavior.
The operation is `ordered x <= +0 ? +0 : x`.
Both zero signs produce positive zero.
NaN values retain their exact sign, signaling bit, and payload.
Positive subnormals remain unchanged.

The [contract](contract.json) requires initialized input storage and a separate writable output allocation.
The [witness](witness.json) contains special FP32 encodings, deterministic arbitrary bit patterns, and initialized output tails.
The [plan](plan.json) has no transformation proposals.
This package adds no production proof module or kernel case to the compiler.

## Run the baseline

Use the pinned toolchain on the existing A100 test host.
Build and check the public compiler:

```sh
make source-public-regression
```

Emit the serial source:

```sh
python3 -m runtime.compiler.source \
  bench/problems/kernelbench_relu/serial/source.mlir \
  --contract bench/problems/kernelbench_relu/serial/contract.json \
  --witness bench/problems/kernelbench_relu/serial/witness.json \
  --device serial-model-preview \
  --output outputs/relu-serial-preview
```

Use the actual CUDA device identity for a native build.
Run the native validation:

```sh
python3 test/differential/test_serial_floating.py
```

The test builds this source and an independent floating-point copy source through the same generic interface.
It checks active lengths zero, one, 17, and 256.
It compares all initialized caller bytes with the original modeled source and an independent raw-bit oracle.
The comparisons include input preservation and output tails.
The test does not measure latency.

The initial validation passes 18 public API tests and eight native A100 cases.
All 58 local regression tests also pass.

## Scope and subsequent work

This capacity is a validation case, not the original KernelBench performance workload.
The original workload has 1,610,612,736 elements.
Its input and output buffers each require 6,442,450,944 bytes.
Dense byte arrays retain a 1 MiB allocation limit.
[Compact buffers](../../../../../../docs/SHARED_LAUNCH_AND_BUFFER_SUPPORT.md) support larger capacities and checked initialization.
Do not compare this small serial case with the recorded full-shape timings.

The shared admission extension supports exact FP32 memory transport, positive zero constants, ordered less-or-equal comparison, and selection.
Floating-point arithmetic, conversions, other text predicates, and scalar floating-point parameters remain outside this public fragment.
Fast-math flags remain excluded.
The exact-byte policy requires actual NaN bits.

The registered `loop.parallelize/v1` pass now transforms this serial source into a checked grid-stride launch.
The external agent guide gives the current API and pass development procedure.
The parallelization report records the completed integration experiment.
The feedback-driven assignment defines the subsequent launch search.
Its report records full-workload launch tuning through the existing shared pass.

The [shared iteration analysis](../../../../../../docs/ITERATION_ANALYSES.md) now checks independence for this source through the generic compiler query.
It requires no production ReLU proof module.
The pass derives coverage, ownership, bounds, framing, and progress from checked source facts.
Candidate admission and launch handling use the shared execution model.
Add coarsening and scheduling only after measured workload needs select those transformations.

The compiler and device correspondence premises remain explicit.
Finite tests do not discharge those premises.
Read the [generic workflow](../../../../../../docs/SOURCE_COMPILER_WORKFLOW.md) for API and replay details.
