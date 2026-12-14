# Quickstart

This tutorial takes a serial integer kernel and produces a parallel, vectorized candidate.
You will admit the source, ask the compiler for checked facts, apply three proved passes, compare executions and replay the result.
It takes approximately ten minutes after [installation](installation.md).

The complete script is [`docs/examples/quickstart.py`](https://github.com/ut-infraai/kcert/blob/main/docs/examples/quickstart.py).
Run all commands from the repository root.

## Before you start

Activate the toolchain, then build the proofs and the public compiler:

```sh
make proof
python3 src/extract/build_public.py
```

Run the complete tutorial:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py
```

The script writes the emitted MLIR for each step and the replay record to `outputs/docs/increment/`.
The sections below explain each operation in the script.
The modeled tutorial uses a symbolic device label and does not need a GPU.

## 1. Read the source

The kernel is the package [`bench/micro/compiler_m2/increment`](https://github.com/ut-infraai/kcert/tree/main/bench/micro/compiler_m2/increment).
It adds one to each element of an `i32` view.
A runtime count `%n` selects the active prefix of the four-element views.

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

The source is the specification.
KCert proves that each candidate preserves the behavior of this program.
For example, `arith.addi` wraps modulo 2^32, so `0xffffffff + 1` gives zero.

## 2. Read the caller contract

A kernel is correct only for the callers that it expects.
The [contract](https://github.com/ut-infraai/kcert/blob/main/bench/micro/compiler_m2/increment/contract.json) states these conditions:

| Argument | Condition |
| --- | --- |
| Input (position 0) | Four-byte alignment, readable, 16 initialized bytes from the view offset |
| Output (position 1) | Four-byte alignment, writable |
| Count (position 2) | From zero through four, inclusive |
| Input and output | Distinct allocations |

The **witness** (`witness.json`) is one concrete caller that satisfies the contract.
It shows that the contract is not empty, and it gives example data.
Its inputs are `0`, `0x7fffffff`, `0x80000000` and `0xffffffff`, followed by eight `0xa5` tail bytes.

The guarantee applies to **every** caller that the contract permits, not only to the witness.
[Caller contracts](../concepts/contracts.md) describes all contract fields.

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

Creating a `Session` **admits** the source:

1. The pinned MLIR parser normalizes the text.
2. The extracted checker decodes the program and validates the witness against the contract.
3. The checker constructs total admission evidence: every load is in bounds and initialized, every store is writable, and the loop terminates, for every permitted caller.

For this loop, the checker derives `0 <= i < n <= 4`.
If the checker cannot construct this evidence, the session is rejected with a `Rejected` exception and diagnostic.

Save the admitted program:

```python
run = Path("outputs/docs/increment")
run.mkdir(parents=True, exist_ok=True)
(run / "01-admitted.mlir").write_bytes(s0.emit_one("increment"))
```

## 4. Rejections leave sessions unchanged

`Session` is immutable: every accepted transform returns a new `Session` with `generation + 1`, and a rejected transform raises `Rejected` without modifying the parent session.

```python
from kcert import Rejected

try:
    s0.lower("increment", "integer.multiply.swap", at=[3, 1])
except Rejected as error:
    assert error.code == "premise_missing", (error.code, str(error))
assert s0.generation == 0
```

Paths are zero-based instruction positions.
The function has three constants, then the loop at `[3]`.
The addition is the second body instruction, at `[3, 1]`, so `integer.multiply.swap` is refused with `premise_missing`.
You can inspect the checked stage metadata at any generation via `s0.stages()` and `s0.stage_description("increment")`.

## 5. Exchange addition operands

Apply a verified pass with `lower(...)`:

```python
s1 = s0.lower("increment", "integer.add.swap", at=[3, 1])
(run / "02-swap.mlir").write_bytes(s1.emit_one("increment"))
```

The addition becomes `%y = arith.addi %one, %x : i32`.
This pass is a small example of a proved rewrite. It does not make the kernel faster.

Each returned `Session` records its `candidate_identity` and `generation` (`s1.generation == 1`).
Because sessions are immutable, you can branch from `s0` or `s1` freely without stale-state errors.

## 6. Parallelize the loop

```python
s2 = s1.lower("increment", "loop.parallelize", at=[3], grid=2, block=8)
(run / "03-parallel.mlir").write_bytes(s2.emit_one("increment"))
assert s2.stages()[0].launch.grid == (2, 1, 1)
assert s2.stages()[0].launch.block == (8, 1, 1)
```

The pass launches two blocks of eight threads.
It inserts seven mapping instructions, so the loop moves to path `[10]`:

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

The shared proofs show valid indices, one owner for each element, complete coverage, no conflicting accesses and completion of all threads.

## 7. Group four elements

```python
s3 = s2.lower("increment", "loop.vectorize", at=[10], width=4)
emission = s3.emit_one("increment")
(run / "04-vector.mlir").write_bytes(emission)
```

The pass groups four consecutive iterations.
A full-group loop handles `n // 4` groups, and a scalar tail handles `n % 4` elements.
Each view has a 16-byte alignment check on the actual address, with a scalar fallback.
Thus the caller's four-byte alignment requirement is still sufficient.

## 8. Compare modeled executions

```python
import copy

for n in range(5):
    caller = copy.deepcopy(witness)
    caller["arguments"][2]["integer"] = n
    assert s3.execute(caller)["allocations"] == s0.execute(caller, original=True)["allocations"]
```

These checks run the candidate and the original source in the model on concrete callers.
They are tests of the interface, not the proof.
The proofs already cover every permitted caller.

## 9. Save and replay

```python
recipe = s3.recipe()
(run / "recipe.json").write_text(json.dumps(recipe, indent=2) + "\n")
replayed = Session.replay(source, contract, recipe, witness=witness, device="docs-a100-test")
assert replayed.candidate_identity == s3.candidate_identity
assert replayed.emit_one("increment") == emission
```

The **recipe** (`kcert.recipe/v1`) binds the problem identity, compiler SHA-256, toolchain pins SHA-256, target, allowed policies, and ordered transform steps.
`Session.replay` admits the source again and re-checks every step through the sealed core.
Anyone with the same compiler build can reproduce the candidate from the recipe.

## 10. Build and run on a GPU (optional)

With the [native tier](installation.md#6-add-native-execution-optional) installed, run:

```sh
PYTHONPATH=. python3 docs/examples/quickstart.py --native --output outputs/docs/increment-native
```

The script reads the actual device identity before intake.
It builds the vectorized candidate, launches it for counts zero through four and compares the outputs with the source.
The build receipt records the lowering tools, binary bytes, launch dimensions, ABI and resources.

!!! note "What the native run depends on"
    Native results also depend on the MLIR, LLVM and `ptxas` tools, the driver and the device.
    These are outside the proofs. [Trust boundary](../concepts/trust-boundary.md) lists them.

## Next steps

- [Your first FP32 kernel](fp32.md): floating-point arithmetic and NaN observations.
- [Bring your own kernel](your-kernel.md): make a package for your own kernel.
- [Caller contracts](../concepts/contracts.md): write the conditions for your callers.
- [Pass catalogue](../reference/passes.md): the passes that you can apply.
