# Getting started: transform integer increment

This tutorial starts with a serial integer kernel and produces a parallel, vectorized candidate.
You will inspect checked facts, apply three shared passes, compare modeled observations, and replay the result.
The complete script is [examples/quickstart.py](examples/quickstart.py).

Read [background](BACKGROUND.md) first if MLIR, SSA, or admission is unfamiliar.
Use [installation](INSTALLATION.md) to install and activate the recorded tools.
Run all commands from the repository root.

## Before you start

Build the extracted public compiler:

```sh
make proof
python3 src/extract/build_public.py
```

The build requires Rocq, Flocq, and OCaml.
The tutorial also requires the pinned MLIR parser.
These commands compile the proof library and build `outputs/public/source_core`.
Use `make source-public-regression` for the broader proof and API test suite.
The modeled tutorial uses a symbolic device label and requires no CUDA context.
The optional native section requires the recorded A100 environment.

Run the complete tutorial:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py
```

The following sections explain each operation in that script.
Python excerpts use the variables introduced in previous sections.
Readable MLIR excerpts preserve the computation and explain generated structure.
Actual emitted files contain generic syntax and generated SSA names.

## 1. Read the source

The package is [compiler_m2/increment](../bench/problems/compiler_m2/increment/).
Its input and output views each contain four `i32` elements.
The runtime count selects an active prefix.

```mlir
module attributes {gpu.container_module} {
  gpu.module @device {
    gpu.func @increment(%input: memref<4xi32>,
                        %output: memref<4xi32>, %n: index) kernel {
      %lower = arith.constant 0 : index
      %step = arith.constant 1 : index
      %one = arith.constant 1 : i32
      scf.for %i = %lower to %n step %step {
        %x = memref.load %input[%i] : memref<4xi32>
        %y = arith.addi %x, %one : i32
        memref.store %y, %output[%i] : memref<4xi32>
      }
      gpu.return
    }
  }
}
```

Integer addition with these properties wraps modulo `2^32`.
For example, bit pattern `0xffffffff` plus one produces zero.
The source itself determines that behavior.

## 2. Inspect the caller contract

The [contract](../bench/problems/compiler_m2/increment/contract.json) requires these conditions:

| Argument | Condition |
| --- | --- |
| Input, position 0 | Four-byte alignment, readable memory, and 16 initialized bytes from the view offset |
| Output, position 1 | Four-byte alignment and writable memory |
| Count, position 2 | Inclusive range zero through four |
| Input and output | Distinct allocations |

The output initialization list is empty because the source stores each active element before observing its result.
Initialized inactive output bytes and allocation tails remain caller-visible.
The witness includes eight tail bytes filled with `0xa5` after each view.

The witness inputs include zero, the largest positive signed `i32`, the sign bit, and all-one bits.
For count four, expected output bit patterns are:

```text
00000001  80000000  80000001  00000000
```

These samples help test the workflow.
Shared admission establishes its guarantee for every input permitted by the contract.
Read [input contracts](INPUT_CONTRACT_MODEL.md) for complete JSON field descriptions.

## 3. Admit the source

```python
import json
from pathlib import Path
from kcert import Session

package = Path("bench/micro/compiler_m2/increment")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
assert s0.validate_caller(witness)
print(s0.registry()["passes"])
```

Intake normalizes the text through the pinned parser and structural converter.
The extracted checker decodes the source, validates its contract witness, and constructs total admission evidence.
The initial stage uses one block and one thread.
Its candidate generation is zero.

For this loop, the checker derives `0 <= i < n <= 4`.
Each load and store accesses four bytes within its view.
Input initialization makes every required load defined.
The positive step and bounded upper limit supply finite execution evidence.

Save the admitted emission:

```python
run = Path("outputs/docs/increment")
run.mkdir(parents=True, exist_ok=True)
(run / "01-admitted.mlir").write_bytes(s0.emit_one("increment"))
```

The [admission chapter](SOURCE_ADMISSION_MODEL.md) explains the certificate construction.

## 4. Check immutability on refusal

`Session` is immutable: a rejected pass raises `Rejected` and leaves the parent session unchanged (`s0.generation == 0`):

```python
from kcert import Rejected

try:
    s0.lower("increment", "integer.multiply.swap", at=[3, 1])
except Rejected as error:
    assert error.code == "premise_missing", (error.code, str(error))
assert s0.generation == 0
```

Paths use zero-based instruction positions.
The function contains three constants followed by the loop at `[3]`.
The first body instruction is its load at `[3, 0]`.
The addition is at `[3, 1]`.

Inspect checked stage metadata at any generation with `s0.stages()` and `s0.stage_description("increment")`.
Pass application checks all required premises (such as iteration independence and bounds) inside the sealed core.

## 5. Exchange addition operands

```python
s1 = s0.lower("increment", "integer.add.swap", at=[3, 1])
(run / "02-swap.mlir").write_bytes(s1.emit_one("increment"))
```

The body addition becomes:

```mlir
%y = arith.addi %one, %x : i32
```

The shared integer theorem proves addition commutative under the checked operation properties.
The extension establishes equal execution and reuses serial admission.
The generation becomes one (`s1.generation == 1`).
This pass is a small example of proof-backed rewriting; it has no measured speed claim.

## 6. Parallelize the loop

```python
s2 = s1.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
(run / "03-parallel.mlir").write_bytes(s2.emit_one("increment"))
assert s2.stages()[0].launch.grid == (2, 1, 1)
assert s2.stages()[0].launch.block == (8, 1, 1)
```

The pass inserts seven mapping instructions before the loop.
The mapped loop therefore moves to `[10]` in this source.
The following excerpt shows the new work assignment:

```mlir
%bid = gpu.block_id x
%tid = gpu.thread_id x
%bdim = gpu.block_dim x
%gdim = gpu.grid_dim x
%block_start = arith.muli %bid, %bdim : index
%owner = arith.addi %block_start, %tid : index
%stride = arith.muli %gdim, %bdim : index
scf.for %i = %owner to %n step %stride {
  %x = memref.load %input[%i] : memref<4xi32>
  %y = arith.addi %one, %x : i32
  memref.store %y, %output[%i] : memref<4xi32>
}
```

The stride is sixteen.
For count four, owners zero through three each process one element.
The remaining owners return after an empty loop.

Shared proofs establish index validity, unique ownership, complete work coverage, nonconflicting memory accesses, and collective completion.
The pass preserves source parameters and the original caller contract.
The [pass catalogue](VERIFIED_PASSES.md#loopparallelize) explains its exact accepted fragment.

<a id="4-apply-vectorization"></a>

## 7. Group four elements

```python
compiler.apply(compiler.propose("loop.vectorize", [10], integers=[4]))
(run / "04-vector.mlir").write_bytes(compiler.emit())
```

The pass groups four consecutive source iterations.
A full-group loop handles `n // 4` groups.
A scalar tail handles `n % 4` elements.
Each memory view has a sixteen-byte actual-address alignment guard and scalar fallback.
The caller's four-byte alignment requirement remains sufficient.

For count four, one owner processes one complete group.
For count three, the tail processes three elements.
The operation order inside each lane retains the source computation.
Shared grouping and transport proofs establish the candidate's complete observation refinement.

## 8. Compare small modeled executions

```python
import copy

for n in range(5):
    caller = copy.deepcopy(witness)
    caller["arguments"][2]["integer"] = n
    assert compiler.execute(caller) == compiler.execute_original(caller)
```

These probes execute both programs on concrete callers.
The complete script also checks independently calculated output bytes and preserved tails.
Source admission and pass soundness already cover every permitted caller.
The finite probes check the executable interface and example data.

Execution probes have evaluator limits.
Increasing the Python request timeout changes waiting time only.
Large benchmark inputs use the separate native workflow described in the [benchmark guide](BENCHMARK_GUIDE.md).

## 9. Save and replay

```python
emission, receipt = compiler.artifact()
(run / "replay.json").write_text(json.dumps(receipt, indent=2) + "\n")
fresh = Compiler(source, contract, witness, device="docs-a100-test")
assert fresh.replay(receipt) == emission
```

The receipt binds source, contract, witness, target, compiler build, normalization, schedule, candidate, and emitted bytes.
Replay reconstructs admission and checks each pass again.
It requires exact identity equality with the recorded candidate.
A changed compiler executable or source package requires a fresh record.

## 10. Build and check on an A100

Run the complete native tutorial in the recorded hardware environment:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py --native --output outputs/docs/increment-native
```

The script obtains the actual device UUID before intake.
It builds the accepted vector candidate and checks counts zero through four.
Each native comparison starts from the original caller allocations.
The build receipt records lowering tools, binary bytes, launch dimensions, ABI, and inspected resources.

Native results still depend on external correspondence premises.
The [correctness chapter](SOURCE_REFINEMENT_MODEL.md#external-correspondence) explains those premises.
Continue with [nested loops](NESTED_LOOP_GUIDE.md) or [FP32 arithmetic](FP32_POINTWISE_GUIDE.md).
