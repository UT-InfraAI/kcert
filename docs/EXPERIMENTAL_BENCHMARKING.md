# Experimental compiler benchmarking

Use this workflow to select shared proof work through measured kernel experiments.

1. Admit the source and apply existing verified passes.
2. Save the partially optimized MLIR, verified replay record, and native baseline.
3. Copy the emitted MLIR and edit the candidate directly.
4. Validate and benchmark the edited file against the saved baseline and matched references.
5. Use the results to select a verified transformation, or a sequence of smaller transformations.
6. Prove and register the selected transformations. Reproduce the measured program through the verified API.

The manual prototype requires no new Rocq constructor or pass registration.
Keep the caller contract and output comparison policy from the verified baseline.
Experimental candidates have the status `experimental-unverified` and `formal_refinement: false`.

The experiment can answer a performance question.
Its finite comparisons cannot establish correctness for every permitted caller.
Registration still requires shared admission, completion, and observation-preservation proofs.

Run `make experimental-source-regression` to build the native checker and run its proposal tests.
The [benchmark guide](BENCHMARK_GUIDE.md) describes comparison and timing scopes.

## Start with a verified candidate

Create a normal `kcert.Session`.
Apply registered passes to obtain a useful baseline.
Save that baseline (its emitted MLIR and `kcert.recipe/v1` recipe) before starting an experiment.

For example, the AWQ GEMV baseline uses parallel reduction, workgroup coalescing, ordered tiling, and loop hints.
The source, caller contract, numerical policy, and verified schedule remain attached to the baseline recipe.

```python
import json
from pathlib import Path
from kcert import Session

# baseline is a verified kcert.Session after registered passes.
before = baseline.emit_one(stage_id, argument_metadata="contract-facts")
recipe = baseline.recipe()
Path("verified-baseline.mlir").write_bytes(before)
Path("verified-baseline-recipe.json").write_text(json.dumps(recipe, indent=2) + "\n")
# Copy verified-baseline.mlir to candidate.mlir to prototype an unverified MLIR edit outside kcert.Session.
```

Any manual edit to `candidate.mlir` sits outside `kcert.Session`: `Session` refuses unverified emissions (`unverified_emission`), and manual prototypes carry no formal refinement guarantee.
Lower and inspect prototypes with the pinned MLIR/NVVM backend tools (`mlir-opt`, `llc`, `ptxas`), keeping the baseline caller contract, output comparison policy, and launch dimensions explicit.

*(Note: the earlier legacy `ManualExperiment`, `FrozenCompiler`, and experimental proposal adapters were retired when the frontend consolidated onto immutable `kcert.Session`; immutable sessions naturally reuse a verified prefix in memory simply by branching from the same `Session` object.)*

## Reuse one checked prefix in a process

Because `kcert.Session` is immutable, reusing a verified prefix across multiple candidate branches requires no wrapper class: hold the prefix `Session` in memory and call `.lower(...)`, `.fuse(...)`, or `.expand(...)` on it for each branch, sharing the persistent worker cache across calls.

The worker and recipe replay verify the source, normalized input, contract, witness, allowed policies, schedule, compiler executable SHA-256, and pins SHA-256.
Caller data and caller evidence are never cached across different callers.

The AWQ extended validator uses exact edge comparisons by default.
For a candidate with FP16 carries, `--policy-case nonzero-coverage` selects the existing FP16 output relation for that fixture.
Its record still reports the stronger exact result, each output's own budget, and an additional one-percent finite layout check.
Nonfinite classes and allocation guards retain strict comparison.
A failed exact diagnostic remains visible in the report.

## Exercise native alignment guards

The native measurement wrapper can shift a canonical allocation inside a larger backing allocation to exercise scalar fallbacks for naturally aligned packet instructions.
The original caller and the shifted native mapping receive fresh contract checks; an offset that violates a typed input alignment is rejected before launch.

## Historical experimental proposal constructors

Earlier prototypes used unverified proposal builders before those passes were proved and registered in the verified pass catalog:

These names belong to the experimental interface.
They do not appear in the verified pass catalog.

| Proposal | Parameters | Constructed program |
| --- | --- | --- |
| `gpu.coarsen_participants` | One factor from the supported launch fragment | Each physical thread executes consecutive virtual thread members around one shared barrier. |
| `gpu.coarsen_participants_strided` | One factor from the supported launch fragment | Each physical thread executes virtual members separated by the new block width. |
| `loop.fuse_readonly_members` | No parameters | Member loops with equal controls share one loop and retain independent scalar carries. |
| `loop.tile_ordered` | Existing loop site and tile parameters | Uses the existing normalized ordered-tiling builder. |
| `loop.unroll_hint` | Existing loop site and hint count | Uses the existing normalized advisory-hint builder. |

Coarsening requires an exactly divisible one-dimensional block and the checked source phase shape.
Fusion currently accepts two through eight members.
Apply fusion immediately after coarsening.
Later proposals discard the source information required by the fusion constructor.

Fusion compares member lower bounds, upper bounds, and steps at runtime.
Equal controls select the joint loop.
Different controls select the original member loops.
The joint loop executes each original body with its own bindings and accumulator.
Publication remains before the barrier, and each original continuation remains after it.

The coalesced AWQ GEMV layout uses `thread_id mod 8` for output selection and `thread_id / 8` for reduction lanes.
Consecutive members share reduction controls when the coarsening factor divides eight.
The strided assignment generally combines different reduction lanes on this source.

## Build and replay records

For existing proposal constructors, the extracted builder constructs normalized MLIR.
Static preparation checks its typed decoding, interface, and supported target layout.
The experimental printer supports tuple results needed by independent carries.
For manual experiments, the adapter supplies the literal file to the backend.
The backend parses and verifies the MLIR before lowering it.
The pinned native backend then lowers the complete emitted MLIR.
It uses the existing strict floating-point flags and inspects the resulting cubin.

| Record | Schema |
| --- | --- |
| Proposal replay | `kcert.experimental-replay/v1` |
| Native build | `kcert.experimental-mlir-nvvm-build/v1` |
| Native measurement | `kcert.experimental-native-measurement/v1` |

A manual record uses the proposal-replay schema with `construction: manual-mlir`.
It includes the literal candidate and patch in `manual_edit`.
Constructor records retain their existing steps.
Replay reconstructs the verified baseline and checks the selected experimental representation.
Records bind the compiler executable, adapter sources, emitted bytes, proposal parameters, launch, backend tools, and binary bytes.
The comparison policy comes from the baseline numerical contract.
It does not constitute a proof that the experiment meets that policy.

The standard build, replay, and measurement interfaces refuse experimental records.
The experimental interface cannot construct a verified execution handle.
The ordinary printer and verified pass catalog retain their existing behavior.

## Validate and measure

Use `runtime.launch.source_benchmark.measure_experimental` with a complete independent comparator.
Supply the same caller data used for the baseline.
Cover empty dimensions, group boundaries, inactive outputs, uninitialized output storage, exceptional values, and fallback cases.
Compare complete allocations and guards.

The [direct MLIR AWQ study](../bench/problems/awq_gemv/optimizations/manual_output_tiles/REPORT.md)
provides literal files, patches, a verified baseline recipe, and matched-reference commands.
The [earlier proposal experiment](../bench/problems/awq_gemv/optimizations/packed_output_experimental/REPORT.md)
provides the complete nine-case validation command.
Its measurement runner also compares every experimental output bit with the verified native baseline on two full-size fixtures.

For a manual arithmetic experiment, keep the baseline numerical policy explicit.
The matched AWQ runner provides `--policy-experimental-variant NAME=BUILD_JSON` for this purpose.
It requires the same immutable source problem, compiler, target, and output policy as the verified control.
It compares each output against its own source-derived diagnostic budget and records whether the native control bits agree.
The ordinary `--experimental-variant` mode additionally requires exact native control bits.
These finite diagnostics do not certify complete output-policy containment.

The matched runner memoizes exact budget results by reduction count, input norm, and numerical policy.
Each output still supplies its own norm. The recurrence and comparison rule retain their definitions.
The archived benchmark source identifies whether a measured run used this setup cache.

Keep compilation, transfer, allocation, and comparison outside the kernel timing interval.
Record raw samples, device occupancy, registers, shared memory, and spills.
Interleave candidates and references when the GPU is shared.
State the contention limits with the reported results.

## Select proof work

Use a repeatable measured improvement to select the next shared proof.
Compare the gain with sample variation and repeat the trial when the decision is unclear.
Record the expected reusable benefit, proof premises, and likely proof cost.
Retain rejected performance hypotheses and their raw results.

For example, a useful manual output tile can suggest these shared steps:

1. Change virtual-to-physical participant assignment while preserving complete coverage and barrier phases.
2. Fuse independent readonly loops while preserving each carry and its operation order.
3. Combine adjacent arithmetic or transport operations under explicit target and numerical premises.

Prove the smallest useful steps that compose into the measured candidate.
Keep kernel dimensions and launch choices in the optimization recipe.
A timing result can justify deferring a pass with a large proof cost and little measured benefit.
A promising proposal still needs complete collective admission and source refinement before public registration.
The source MLIR remains the behavior reference throughout this process.
