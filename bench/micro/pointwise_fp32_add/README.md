# FP32 pointwise addition

This package supplies the serial source for the FP32 arithmetic compiler experiment.
It computes one FP32 addition per active element.
The source MLIR defines behavior; the package adds no production Rocq kernel module.

Use `source.mlir`, `contract.json`, and `witness.json` with the public compiler.
The loop path is `[2]`; after parallelization it is `[9]`.
The plan gives the numerical policy and completion sequence.

The package has 256-element identity-layout views and a runtime active count.
Its witness uses finite values and initialized sentinel tails.
The contract permits all FP32 input bits.
Native NaN results therefore require the documented arithmetic relation rather than exact payload equality.

This is a project integration workload.
The completed study records the supported proof boundary, native checks, and resident timings.
It has no KernelBench attribution.
