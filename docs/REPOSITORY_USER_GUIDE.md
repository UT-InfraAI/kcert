# User guide: add and optimize a kernel

Use this guide after the [integer tutorial](GETTING_STARTED.md).
It explains how to prepare another workload, use shared passes, and record reproducible native evidence.
The [compiler reference](COMPILER_REFERENCE.md) supplies exact API fields and limits.

## Add a kernel

Create a package under `bench/problems/<kernel>/`.
Use this structure:

```text
bench/problems/<kernel>/
  README.md
  source.mlir
  contract.json
  witness.json
  callers/
  optimizations/
    <experiment>/
      PLAN.md
      DECISIONS.md
      REPORT.md
      experiment.py
```

| File or directory | Content |
| --- | --- |
| `README.md` | Workload origin, computation, shapes, numerical requirements, and reproduction commands |
| `source.mlir` | Immutable serial behavior for this workload experiment |
| `contract.json` | Scalar bounds and initial memory conditions |
| `witness.json` | One valid caller proving the contract nonempty |
| `callers/` | Small edge cases and native comparison data or generators |
| `PLAN.md` | Hypothesis, candidates, checks, timing scope, and completion criteria |
| `DECISIONS.md` | Feedback, rejections, measurements, and reasons for subsequent choices |
| `REPORT.md` | Selected result, exact revision, validation scope, timings, and limitations |
| `experiment.py` | Client that uses the public compiler and receipt-bound native workflow |

Copy the shape of [increment](../bench/problems/compiler_m2/increment/) or [FP32 addition](../bench/problems/pointwise_fp32_add/).
Use the current supported source fragment.
For multidimensional source calculations, use checked linearized indices into static rank-one views.
Nested serial admission is available.
The [rectangular pass](../src/forms/loop_rectangular/README.md) maps independent nested loops with readonly row setup and a constant pitch.

## Choose the source and contract

Write the simplest serial source that expresses the intended computation precisely.
Explain active counts, capacity, alias behavior, and integer or floating semantics in the package README.
Keep the source fixed during a candidate comparison.

Derive types, layouts, constants, and operation effects from MLIR.
Put caller bounds, permissions, initialization, alignment, and allocation separation in the contract.
Use [input contracts](INPUT_CONTRACT_MODEL.md) to construct the schema and witness.
Keep result formulas in source explanations or independent test oracles.

A supported package uses shared admission and pass proofs.
If intake rejects a required feature, capture the smallest source and its diagnostic.
The [campaign guide](project/contributing.md) explains how to request a shared extension.

## Inspect intake and passes

```python
import json
from pathlib import Path
from kcert import Session

package = Path("bench/micro/compiler_m2/increment")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
print(s0.registry())
```

The symbolic label supports model-only exploration.
For a native session, select `target="a100@v0"` or `target="h100@v0"` and build via `s.build(...)` + `kcert.launch.CompiledPipeline.from_build(...)`.

## Select a pass

Apply verified passes to obtain new immutable sessions:

```python
s1 = s0.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
s2 = s1.lower("increment", "loop.vectorize", at=[10], width=4)
```

These paths apply to the unchanged increment fixture.
Choose stage names and paths (or `{kcert.id = "..."}` labels) from your actual current program for another package.
Rewrites can change instruction positions.
The pass implementation checks its own premises during application.

Use measured feedback and inspected native instructions to select a small set of launch candidates.
Keep source, contract, numerical policy, and benchmark workload fixed.
Record rejected requests with enough information to reproduce them.
Read the [pass catalogue](VERIFIED_PASSES.md) before attributing rejection to missing proof support.

## Save a candidate

```python
run = Path("outputs/my-increment")
run.mkdir(parents=True, exist_ok=True)
emission = s2.emit_one("increment")
recipe = s2.recipe()
(run / "candidate.mlir").write_bytes(emission)
(run / "recipe.json").write_text(json.dumps(recipe, indent=2) + "\n")
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.candidate_identity == s2.candidate_identity
assert replayed.emit_one("increment") == emission
```

Replay rechecks source admission and the recorded pass schedule.
After rebuilding the compiler, create fresh sessions and records.
Candidate identity binds the exact accepted emission.
Preserve that binding through the builder and launch wrapper.

## Build and validate

Create a fresh session using the actual device identity, then apply the same checked pass choices:

```python
from runtime.build.source_artifact import build
from runtime.launch.source import device_identity, execute

native = Compiler(source, contract, witness, device=device_identity())
native.apply(native.propose("loop.parallelize", [3], integers=[2, 8]))
native.apply(native.propose("loop.vectorize", [10], integers=[4]))
receipt_path = build(native, Path("outputs/my-increment/native"))
observation = execute(native, receipt_path, witness)
assert observation == native.execute_original(witness)
```

The high-level builder requires CUDA for loaded resource inspection.
The wrapper validates actual allocations and compares supported source-derived observations.
The [tutorial script](examples/quickstart.py) provides complete count, tail, and edge-value checks.
For arithmetic NaNs, use the wrapper's numerical relation as described in the [FP32 guide](FP32_POINTWISE_GUIDE.md).

Check zero counts, one element, full groups, scalar tails, and maximum permitted counts.
Check preserved input, inactive output, allocation tails, and external guards.
Check actual pointer alignment residues and relevant numerical edge values.
Retain exact callers, binary receipts, comparison scope, and results.

For large buffers, use compact initialization and an explicit native comparator.
Bounded windows provide finite evidence for the selected byte intervals.
Final full-workload comparisons require a comparator that covers the complete stated workload.
The [benchmark guide](BENCHMARK_GUIDE.md) describes this distinction.

## Extend a shared pass

Place generic analyses in `analyses/` and transformation implementations in `forms/<pass>/`.
Place semantics and target capability contracts in `spec/`.
Place experiment hypotheses and measurements in the kernel package.

A new pass must construct candidate admission, preserve the caller signature, and prove complete observation refinement.
Test it on at least two source bodies to expose accidental workload dependence.
Integrate extraction, public requests, replay, emission, backend inspection, and applicable native checks.
The [extension guide](project/contributing.md) gives detailed proof and integration steps.

## Report a result

State the original source and contract identities, compiler revision, device, passes, launch, and exact binary receipt.
Separate admission, build, validation, setup, and timing costs.
Report CUDA-event and synchronized-host measurements with their definitions.
Describe rejected candidates and unsupported capabilities explicitly.

The [ReLU report](../bench/problems/kernelbench_relu/optimizations/vectorize/REPORT.md) and
[FP32 study](../bench/problems/pointwise_fp32_add/optimizations/baseline/REPORT.md) provide completed examples.
Their historical timings apply to their recorded workloads and environments.
