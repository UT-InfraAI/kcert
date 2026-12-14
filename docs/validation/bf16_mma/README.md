# BF16 dot and Tensor Core validation

The checked Session passes accept a strict FP32 multiply/add fold over two
BF16 inputs with fixed K = 16. A and the transposed B are contiguous rank-one
views. Output is row-major FP32. The source has a caller-bounded row count and
writes only that prefix of the tile.

| Pass | A100 | H100 / GH200 |
| --- | --- | --- |
| `contraction.bf16_mma_gemm` | 16 × 8 via `mma.sync` | 64 × 8 via `wgmma` |
| `parallel-bf16-dot` | Up to 16 rows, 1 or 8 columns | Up to 64 rows, 1 or 8 columns |
| `parallel-bf16-dot-tree` | Up to 16 rows, 1 or 8 columns | Up to 64 rows, 1 or 8 columns |

The parallel kernels divide the K terms cyclically among groups of four lanes.
The linear pass adds partials in lane order. The tree pass joins adjacent pairs
before adding the two sums. All three kernels store the native result directly.

To select these terminal lowerings, construct a single-stage Session with
`allowed_policies=("exact", "bf16-dot-native/v1")` and pass
`policy="bf16-dot-native/v1"` to `Session.lower`. The launch precondition
requires finite BF16 operands, exact FP32 products, and the headroom needed by
the selected proof. The MMA schedule also requires its device envelope guard.
`Session.output_budgets(stage, caller)` checks that domain on the stage-entry
snapshot and returns a budget for each active FP32 output. Keep the operands
unchanged between that snapshot and launch to use the checked budgets.
`runtime.launch.numerical_observation.prepare_stage` checks the source and
candidate bindings, and `matches` checks the resulting device words and the
untouched bytes against the source observation from
`Session.execute(caller, original=True)`.

The MMA theorem bounds the written accumulator under the selected device's
conformance premise. The parallel theorem bounds the four lane-local FMA
chains and the selected join. The cancellation regression distinguishes the
native parallel results from the serial source and the tree from the linear
join.

Run the Session admission and replay tests with
`PYTHONPATH=.:test/differential python -m unittest test_bfloat_dot_tiles`.
On a GPU with the pinned toolchain, set `KCERT_PROFILE` to `a100@v0` or
`h100@v0` and run
`PYTHONPATH=.:test/differential python -m unittest test_gpu_conformance.GpuConformanceTests.test_bfloat_mma_and_parallel_dots_match_oracle`.

[results.json](results.json) records the BF16 instruction sweeps. Its
subnormal tiles passed, but a later A100 test with mixed operands violates the
envelope when an operand is subnormal
([mma_edge_operands](../mma_edge_operands/README.md)), and so does a
GH200 `wgmma`. On `a100@v0` and `h100@v0` the MMA schedule therefore requires
zero or normal operands, and the caller check refuses a subnormal one. The
parallel schedules still accept every finite operand.
