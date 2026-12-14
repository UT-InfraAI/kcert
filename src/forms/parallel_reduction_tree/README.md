# Balanced joins of published FP32 partials

Status: the pass is registered in catalog version 10. The full formal audit, both compiler backends, public API checks, and nine native cases pass. The AWQ experiment measures a latency increase, so AWQ retains its ordered join.

## What the pass does

`parallel-half-dot-fp16-tree/v1` converts an admitted FP16 dot-product loop into parallel FP32 worker reductions. Each worker publishes one FP32 partial and one validity word. A barrier makes these values available to the leader. The leader checks the validity words, joins the partials with a balanced tree, and converts the result to FP16. If a validity check fails, it executes the original dot product.

For four partials, the fast branch has this arithmetic:

```mlir
%a = arith.addf %p0, %p1 : f32
%b = arith.addf %p2, %p3 : f32
%sum = arith.addf %a, %b : f32
%out = arith.truncf %sum : f32 to f16
```

A plan for 32 partials has 31 joins and depth five. The first implementation retains the old leader loop to compute validity. Its FP32 sum becomes unused. Native inspection must establish which unused instructions the backend removes.

The pass uses the existing `fp16-rounded-dot/v1` policy. Its complete-output law derives the error budget from the immutable source operands. Runtime product guards and count limits establish the required numerical premises. Empty reductions return zero. Unsupported arithmetic values select the original fallback.

## Use the compiler

This example uses the admitted AWQ source package. The pass also uses source-derived checks for its loop shape, operand prefix, and scalar output store.

```python
from bench.problems.awq_gemv.optimizations.wide_parallel.suite import Shape
from runtime.compiler.source import Compiler
from runtime.search.source_structure import emitted_loop_paths

source, contract, witness = Shape(k=256, columns=128).package()
c = Compiler(source, contract, witness,
             device="balanced-tree-a100",
             numerical_policy="fp16-rounded-dot/v1")
c.apply(c.propose("parallel-half-dot-fp16-tree", [13, 2, 8], integers=[32]))

worker = emitted_loop_paths(c.emit())[0]
c.apply(c.propose("loop.tile_ordered", worker, integers=[16, 32]))
c.apply(c.propose("gpu.coalesce_workgroups", [], integers=[8]))
mlir, receipt = c.artifact()
```

The site path identifies the original outer, column, and reduction loops. The integer parameter sets the worker count. The compiler checks the target launch limits before it builds the static tree.

This is an initial numerical step. It requires an exact current history and constructs its candidate from the immutable original. Exact mapping steps can precede it. After this step, exact tiling, workgroup coalescing, and supported local transformations can continue. A second initial numerical step fails its history check. This keeps the selected source budget bound to the complete candidate.

## Where the implementation is

| Layer | Files | Evidence or data |
|---|---|---|
| Plan | `analyses/base/BalancedReductionPlan.v`, `ReductionPlanExecution.v` | Complete ordered leaves, unique participants, join count, actual FP32 plan execution. |
| Runtime instructions | `domains/halfdot/ReductionPartialLoads.v`, `ReductionTreeProgram.v`, `PublishedReductionTree.v` | Actual typed partial reads, fresh SSA bindings, memory frames, actual joins. |
| Output branch | `domains/halfdot/PublishedReductionFastExecution.v`, `TreeLeaderOutputExecution.v`, `TreeOutputSyntax.v` | Final conversion, validity dispatch, exact fallback, literal branch checks. |
| Immutable source | `domains/halfdot/TreeImmutableOutput.v`, `TreeImmutableOutputBoundary.v` | Checked operand transport, actual source output, complete thread prefix. |
| Worker and phase | `core/CheckedParallelWorker*.v`, `ParallelWorker*.v`, `ParallelPhase*.v` | Source origins, source partitions, publication values, launch evidence, released memory, caller frames, output coverage. |
| Numerical output | `analyses/numerics/LeaderTreeArithmetic.v`, `TreeActualOutputArithmetic.v`, `ActualTreeOutputBudget.v`, `Tree*NumericalOutput.v`, `TreeOutputBudget*.v` | Source-derived FP16 budget and stored bits for every completed schedule. |
| Whole kernel | `numerics/output/TreeParallelActiveOutput.v`, `TreeParallelNumericalRefinement.v` | Active output slots, all caller bytes, original input domain, numerical refinement. |
| Constructor and catalog | `domains/halfdot/BalancedHalfDotRewrite.v`, `domains/halfdot/TreeParallelEntry.v`, `TreeParallelProposal.v`, `numerics/registry/TreeParallelRegisteredPass.v`, `RegisteredNestedGateway.v` | Normalized candidate, finite admission and syntax checks, policy and history checks, tracked registration. |

Kernels supply source MLIR, contracts, and finite schedule choices. These shared modules supply the proofs. The finite constructor derives phase admission and checks the source-to-worker correspondence. The whole-kernel theorem uses those certificates to establish candidate completion and the original caller-memory observation.

## Validation and measurement

The registered-pass archive records 9,817 strict entries without axioms, 430 exact reviewed numerical dependency sets, 118 closed component entries, 28 formal examples, and both sealed backends. All 57 public regressions pass. Final tree and native parity checks also pass after the source cleanup. The compiler input snapshot matches the test host.

Run `make balanced-source-regression` after you build both sealed compiler backends. This checks normalized-to-runtime correspondence, malformed cases, modeled output, replay, policy refusal, and composition with exact passes.

The wider native harness accepts `--parallel-join tree`. It retains `--parallel-join ordered` as the default. Use the same tile, unroll, coalescing, caller facts, inputs, and timing conditions to compare the joins. Report complete native diagnostics and resource use with the timing result.
