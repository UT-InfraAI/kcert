# Generic loop parallelization

The public name `loop.parallelize`, version 1, is registered.
The extension constructs a checked `source_step` with universal collective admission and complete source-stage refinement.
Integer and FP32 sources use the same reusable implementation.

## Request schema

| Field | Required value |
| --- | --- |
| Name | `loop.parallelize` |
| Version | `1` |
| Stage | `normalized-gpu` |
| Sites | One top-level loop position: `[site]` |
| Integers | `[grid_x, block_x]` |
| Strings | `[]` |

Instruction positions start at zero.
Grid and block dimensions must be positive signed-i32 values.
The target launch checker also checks its limits.
The launch has unit Y and Z dimensions.
Its participant representation is `CompleteLaunchParticipants`.
Its dynamic workgroup byte request is zero.

## Usage example

Build the public compiler with the [pinned tools](../../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
make source-public-regression
```

Run this complete Python example from the repository root:

```python
import json
from pathlib import Path
from runtime.compiler.source import Compiler

package = Path("bench/problems/kernelbench_relu/serial")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
compiler = Compiler(source, contract, witness, device="m2-a100-test")

facts = compiler.query("memory.iteration-independence", [3], None)
assert facts["status"] == "proved", facts
proposal = compiler.propose("loop.parallelize", [3], integers=[2, 8])
compiler.apply(proposal)
assert compiler.description["grid_dim"] == [2, 1, 1]
assert compiler.description["block_dim"] == [8, 1, 1]
assert compiler.execute(witness) == compiler.execute_original(witness)

emission, replay = compiler.artifact()
fresh = Compiler(source, contract, witness, device="m2-a100-test")
assert fresh.replay(replay) == emission
```

The analysis query is useful for inspection; the pass checks independence again during preparation.
Select the actual top-level loop position for each source.
The unchanged serial ReLU and integer increment sources both use position three.
The pass accepts serial stages only.
A second parallelization request requires unsupported additional evidence and is rejected.

## Structural fragment

The prefix contains constants only.
The selected loop is the final instruction before an empty `gpu.return`.
The loop starts at a checked zero constant and uses a checked unit-step constant.
Its body contains a straight primitive sequence with an empty yield.
A lazy guarded software conditional counts as one primitive, because it decodes as one floating instruction.
The [scalar control guide](../../../docs/SCALAR_CONTROL_GUIDE.md#run-a-declared-software-unary-only-when-necessary) gives its exact shape.
The loop has no carried values or results.
Mapped admission and iteration independence check the actual decoded body.
The shared [iteration analysis](../../../docs/ITERATION_ANALYSES.md) accepts
induction-indexed writes and admitted rank-one readonly loads, including scalar
broadcasts and computed read indices. Potential read/write conflicts require
caller separation unless both accesses retain direct induction-index ownership.
The rewrite leaves each original load and arithmetic instruction in place.

The rewrite retains the original loop body.
It generates these bounds:

```text
start = block_id * block_dim + thread_id
stride = grid_dim * block_dim
```

All seven generated SSA identities exceed every identity in the original function.
The rewrite changes known launch assertions to match the proposed shape.
The signature, symbol, caller values, allocation table, and scratch instances remain unchanged.
The source policy and caller contract remain unchanged.

## MLIR before and after

These readable ReLU function-body excerpts omit unchanged constants, wrappers, and the final `gpu.return`.
The actual printer uses generic syntax and generated SSA names.

Before:

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %input[%i] : memref<256xf32>
  %nonpositive = arith.cmpf ole, %x, %zero : f32
  %y = arith.select %nonpositive, %zero, %x : f32
  memref.store %y, %output[%i] : memref<256xf32>
}
```

After:

```mlir
%bid = gpu.block_id x
%tid = gpu.thread_id x
%bdim = gpu.block_dim x
%gdim = gpu.grid_dim x
%block_start = arith.muli %bid, %bdim : index
%owner = arith.addi %block_start, %tid : index
%stride = arith.muli %gdim, %bdim : index
scf.for %i = %owner to %n step %stride {
  %x = memref.load %input[%i] : memref<256xf32>
  %nonpositive = arith.cmpf ole, %x, %zero : f32
  %y = arith.select %nonpositive, %zero, %x : f32
  memref.store %y, %output[%i] : memref<256xf32>
}
```

The function also gains checked known grid and block dimensions matching the request.
For `[2, 8]`, each thread processes `owner + 16*k` while that index is below `n`.
Every source index has one physical owner.
Inactive owners execute no body instructions.
Loads, stores, comparisons, and selections remain scalar.
Apply [vectorization](../loop_vectorize/README.md) separately to group memory transfers.

## Rocq proof structure

This commented pseudocode omits dependent arguments:

```coq
(* Only an admitted serial stage can enter parallel preparation. *)
match prepare_parallel_source target source selector schema serial parameters with
| Some prepared =>
    (* Check the source-derived independence fact and target launch limits.
       Decode the proposed AST and certify actual per-thread execution.
       Grid-stride coverage and unique ownership account for all iterations. *)
    Some {| step_source := parallel_next_source prepared;
            step_checked := LaunchedSourceStage
                              (prepared_parallel_admitted prepared);
            step_parameters := parallel_parameters_equal prepared;
            step_refinement := prepared_parallel_refines prepared |}
| None => None
end.
(* Admission supplies safety, progress, independence, layout, and phase facts.
   Refinement connects complete collective results to the serial source.
   The candidate engine composes this evidence with earlier source steps. *)
```

## Checked evidence and limitations

[GridStride.v](../../analyses/affine/GridStride.v) proves coverage, unique ownership, inactive work, and final-update bounds over mathematical integers.
[Rewrite.v](Rewrite.v) proves the request schema, fresh identities, unchanged loop body, and unchanged signature.
[Preparation.v](Preparation.v) checks target launch limits, original iteration independence, candidate decoding, signature equality, and mapped admission.
Its execution theorem applies to each physical context under the original caller contract.
Its launch adapter preserves the caller data.
`analyses/base/CompleteLaunchInitialization.v` derives complete-launch initialization from checked shape and body premises.
Its shared proofs establish valid contexts, distinct physical owners, and complete block and grid coverage.
The extracted preparation checker uses these proofs without participant enumeration.
Read the [complete-launch guide](../../../docs/COMPLETE_LAUNCH_ADMISSION.md) for the formal interface and validation procedure.
`framework/SourceContractTransport.v` preserves the existing satisfiability witness after exact decoded signature equality.
This avoids rescanning compact buffer capacity during rewrite preparation.

[Admission.v](Admission.v) derives universal invocation initialization and collective phase admission under the original caller contract.
Its admitted launch stage covers reachable-state safety, progress, frontier independence, valid layouts, and trace phase order.
`analyses/execution/IterationControl.v` and `analyses/collective/IterationCollective.v` connect actual accesses to original body instructions and assigned iteration indices.
[MappedRefinement.v](MappedRefinement.v) proves complete source-stage observation refinement for every original-contract caller.
The shared exact-memory correspondence constructs a finished collective schedule with the serial evaluation's complete memory.
Existing confluence compares all complete admitted schedules with that reference.
[Extension.v](Extension.v) registers this proved source step.
The experiment report records validation results and remaining limitations.

## Rejection cases

These cases return `unproved-premise`:

| Request or source condition | Failed condition |
| --- | --- |
| Nested path, wrong instruction, extra parameters, or nonempty strings | Request schema or selected loop fragment |
| Zero or negative dimensions, dimensions above signed-i32 bounds | Positive dimension schema |
| Block size above target limits, such as `[1, 2048]` | Target launch legality |
| Missing required input/output separation | Checked iteration independence |
| Nested control, carried values, nonunit source step, or unsupported prefix | Serial elementwise fragment |
| A second parallelization request | Serial input stage requirement |

Portable bounds checks can also reject an unsupported count or stride range.
Rejection preserves the current candidate and schedule.
Create fresh proposals after accepted changes.
See the [pass catalogue](../../../docs/VERIFIED_PASSES.md#understand-rejection) for name, version, stage, and stale-candidate errors.

## Tests

Run the focused gate in the pinned host environment:

```sh
make parallelize-regression
```

The gate checks integer and FP32 preparation and admitted-stage construction through the same production rules.
It compares six bounded integer collective executions with complete serial fixture bytes.
It parses two actual extracted prototype emissions with the pinned MLIR tool.
The prototype files are marked `unaccepted`.
The gate does not compile or launch these prototypes on the GPU.
Finite comparisons supply additional comparison evidence for their recorded cases only.
The universal refinement theorem supplies production candidate evidence.
Public tests apply and replay integer and ReLU mappings, including stale bindings and malformed requests.
