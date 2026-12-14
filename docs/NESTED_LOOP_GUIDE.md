# Nested loops: compose admission across regions

This example increments a rectangular active region stored in a sixteen-element integer buffer.
Its row stride is four elements.
The source has two nested serial loops and uses the shared admission registry.

This example uses the [nested increment fixture](../test/compiler/fixtures/admission/nested_increment/) with `kcert.Session`.
New workload packages belong under `bench/problems/`, as described in the [user guide](REPOSITORY_USER_GUIDE.md).

## Source program

The following excerpt contains the complete function body.
The fixture supplies the GPU module and kernel wrapper.

```mlir
%lower = arith.constant 0 : index
%step = arith.constant 1 : index
%stride = arith.constant 4 : index
%one = arith.constant 1 : i32
scf.for %i = %lower to %rows step %step {
  %row = arith.muli %i, %stride : index
  scf.for %j = %lower to %cols step %step {
    %k = arith.addi %row, %j : index
    %x = memref.load %input[%k] : memref<16xi32>
    %y = arith.addi %x, %one : i32
    memref.store %y, %output[%k] : memref<16xi32>
  }
}
gpu.return
```

The input and output types declare static capacity sixteen.
The contract gives inclusive bounds `0 <= rows <= 4` and `0 <= cols <= 4`.
The input has sixty-four initialized bytes.
The output is writable and occupies a separate allocation.

For `rows = 2` and `cols = 3`, active indices are `0, 1, 2, 4, 5, 6`.
Indices three and seven remain unchanged.
The remaining rows and allocation tails also remain unchanged.

## What admission derives

The outer loop rule introduces `0 <= i < 4` in the body facts.
The bounded-index rule derives `0 <= row <= 12` from `row = 4*i`.
The inner loop rule introduces `0 <= j < 4`.
The addition rule derives `0 <= k <= 15`.

These intervals establish valid four-byte accesses within both sixteen-element views.
Input initialization establishes defined loads.
Integer addition supplies a defined `i32` result.
Nested loop certificates establish finite execution and preserve initialization validity across memory updates.

The checker recursively visits the source AST.
It combines certificates for instructions, sequences, and loop bodies.
It records a sufficient execution budget using binary naturals.
It constructs execution evidence from bounds and body certificates.

## Apply an existing transformation

```python
import json
from pathlib import Path
from kcert import Session

package = Path("test/compiler/fixtures/admission/nested_increment")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
stage = s0.stages()[0].id
s1 = s0.lower(stage, "integer.add.swap", at=[4, 1, 2])
assert s1.execute(witness)["allocations"] == s0.execute(witness, original=True)["allocations"]
```

Path `[4]` selects the outer loop after four constants.
Path `[4, 1]` selects the inner loop after `%row`.
Path `[4, 1, 2]` selects the inner body's addition.
The operand pass uses its shared commutation proof at that nested site.

## Inspect a rejected bound

Increase the contract's column upper bound to five while keeping the source unchanged:

```python
import copy
from kcert import Rejected, Session

wider = copy.deepcopy(contract)
wider["scalars"][1]["upper"] = 5
try:
    Session(source, wider, witness=witness, target="a100@v0", device="docs-a100-test")
except Rejected as error:
    print(error.diagnostic)
```

The diagnostic is:

```json
{"path": [4, 1, 1], "reason": "no-instruction-admission-rule"}
```

The path selects the load inside the inner loop.
The widened domain permits `i = 3`, `j = 4`, and `k = 16`.
That load reaches beyond the declared view.
The sample witness can remain valid while universal source admission fails for the wider contract.

## Serial dependencies and optimization scope

Nested admission also supports initialized memory accumulation.
The [dependent fixture](../test/compiler/fixtures/admission/nested_dependent/source.mlir) repeatedly updates an output element inside its inner loop.
Each iteration reads the preceding stored accumulator.
The output contract requires initial values because the first update loads that memory.

Serial admission establishes the validity of that dependency.
Parallelization requires an additional independence theorem and a supported mapping constructor.
The current `loop.parallelize` checker accepts a flat body with direct induction-index accesses.
It rejects this nested outer loop with `unproved-premise`.

The registered `loop.map_rectangular/v1` pass uses shared nested admission and
mapping proofs for two independent loops with readonly row setup. The
[row-scaling example](../src/forms/loop_rectangular/README.md) gives the source
shape, request, checked premises, and replay command. This accumulation fixture
has dependent updates and remains outside that pass's fragment.
A reduction pass must additionally preserve the dependency and its numerical policy.
The [extension guide](project/contributing.md) explains how to package those shared proofs.

## Map independent rows

The [row-scaling package](../bench/problems/kernelbench_diagonal_matmul/README.md) provides a small independent source with four rows and four columns.
Each row loads one FP32 scale before its inner loop.
The inner body multiplies the input matrix element and stores the result.
Its contract supplies initialized inputs, writable output, and separation from both inputs.

Apply the shared mapping pass to the outer loop:

```python
import copy
import json
from pathlib import Path
from kcert import Session

package = Path("bench/problems/kernelbench_diagonal_matmul")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
stage = s0.stages()[0].id
s1 = s0.lower(stage, "loop.map_rectangular", at=[3], integers=[2, 2])

for rows in range(5):
    caller = copy.deepcopy(witness)
    caller["arguments"][-1]["integer"] = rows
    assert s1.execute(caller)["allocations"] == s0.execute(caller, original=True)["allocations"]

emitted = s1.emit_one(stage)
recipe = s1.recipe()
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.emit_one(stage) == emitted
```

Site `[3]` selects the outer loop after three index constants.
The `2 x 2` launch gives block zero rows zero and two, and block one rows one and three.
Thread zero processes columns zero and two; thread one processes columns one and three.
Each thread repeats the readonly scale load for its rows.
The compiler checks ownership, bounds, independence, target limits, and candidate admission through the shared pass.
The workload supplies source and caller data.
It adds no production theorem.

The small checks cover zero through four active rows and complete modeled allocation observations.
The [full-workload report](../bench/problems/kernelbench_diagonal_matmul/optimizations/rectangular/REPORT.md) uses the same pass on 4096-by-4096 FP32 data.
Its selected `4096 x 512` launch has an event median of 0.096256 ms.
Matched resident PyTorch has an event median of 0.097280 ms, with overlapping sample ranges.
Native comparisons retain the external correspondence and numerical execution coupling obligations.
