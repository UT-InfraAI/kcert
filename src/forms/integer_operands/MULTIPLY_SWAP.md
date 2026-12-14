# Integer multiplication operand exchange

`integer.multiply.swap/v1` exchanges the two operands of an admitted integer `arith.muli` instruction.
It preserves complete modeled observations and the serial launch.
The pass has no measured performance claim.

## Request schema and conditions

| Field | Required value |
| --- | --- |
| Name | `integer.multiply.swap` |
| Version | `1` |
| Stage | `normalized-gpu` |
| Sites | One instruction path, such as `[2, 1]` |
| Integers | `[]` |
| Strings | `[]` |

Paths count instructions from zero and can descend into a loop body.
The selected instruction must be a primitive `arith.muli` with two distinct operand identities.
The candidate must be serial and supported by the shared source admission and region equivalence checks.
Results, types, attributes, static sites, and other instructions retain their existing values.

The rewrite is an operand exchange, including for admitted index multiplication.
It supplies no reassociation, overflow-policy change, or floating-point rewrite.

## Usage example

Build the public compiler with the [pinned tools](../../docs/REPRODUCTION_GUIDE.md#environment):

```sh
make source-public-regression
```

Run this Python example from the repository root:

```python
import json
from pathlib import Path
from runtime.compiler.source import Compiler

package = Path("bench/problems/compiler_m2/scaled_add")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
compiler = Compiler(source, contract, witness, device="m2-a100-test")
before = compiler.emit()

# Top-level loop 2; body instruction 1 is arith.muli.
compiler.apply(compiler.propose("integer.multiply.swap", [2, 1]))
assert compiler.emit() != before
assert compiler.execute(witness) == compiler.execute_original(witness)

# Operand exchange preserves paths, so this later addition stays at [2, 3].
compiler.apply(compiler.propose("integer.add.swap", [2, 3]))
assert compiler.description["generation"] == 2
assert compiler.execute(witness) == compiler.execute_original(witness)

emission, replay = compiler.artifact()
fresh = Compiler(source, contract, witness, device="m2-a100-test")
assert fresh.replay(replay) == emission
```

The symbolic device label permits modeled checks without a CUDA context.
The selected paths apply to this unchanged fixture only.

## MLIR before and after

These readable loop excerpts show the multiplication change alone.
The printer uses generated SSA names and generic operation syntax.

Before:

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %a[%i] : memref<4xi32>
  %product = arith.muli %x, %s : i32
  %z = memref.load %b[%i] : memref<4xi32>
  %y = arith.addi %product, %z : i32
  memref.store %y, %c[%i] : memref<4xi32>
}
```

After:

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %a[%i] : memref<4xi32>
  %product = arith.muli %s, %x : i32
  %z = memref.load %b[%i] : memref<4xi32>
  %y = arith.addi %product, %z : i32
  memref.store %y, %c[%i] : memref<4xi32>
}
```

The second pass in the Python example also changes the addition to `arith.addi %z, %product`.

## Rocq proof structure

The following block is commented pseudocode, with dependent arguments omitted:

```coq
(* The registered multiply extension uses the same shared certifier as add. *)
match rewrite_operand_source "arith.muli" parameters source with
| Some next =>
    match certify_source_step checked next with
    | Some step =>
        (* Check admitted serial execution and the unchanged signature.
           Validate equivalence of the selected before/after instructions. *)
        match analysis_check instruction_equivalence_analysis
                (before, after) tt tt with
        | WitnessProved => Some step
        | _ => None
        end
    | None => None
    end
| None => None
end.
(* Integer multiplication commutativity preserves the scalar result.
   Whole-region equivalence establishes complete observation refinement.
   The candidate engine composes this refinement with previous source steps. *)
```

| Source | Responsibility |
| --- | --- |
| [Multiply.v](Multiply.v) | Register the name, version, and stage |
| [Rewrite.v](Rewrite.v) | Select the primitive and exchange its operands |
| [Certification.v](Certification.v) | Reuse the shared operand checker and instruction analysis |
| [SourceStepCheck.v](../../framework/SourceStepCheck.v) | Recheck admission and establish serial stage refinement |
| [SourcePass.v](../../framework/SourcePass.v) | Compose refinement with earlier checked transformations |

## Rejections and validation

Wrong paths, non-multiply instructions, identical operands, or nonempty parameter lists return `unproved-premise`.
An already launched candidate also returns `unproved-premise` through the serial certifier.
Create a fresh proposal after every accepted pass to avoid `stale-candidate`.
See the [pass catalogue](../../docs/VERIFIED_PASSES.md#understand-rejection) for routing errors.

Run the formal and public checks:

```sh
make source-pass-regression source-public-regression
```

[SourcePassRegression.v](../../test/problem/SourcePassRegression.v) checks both registered operand extensions and deterministic replay.
[test_source_api.py](../../test/compiler/test_source_api.py) checks multiply/add composition through the same public engine.
Native correspondence retains the [external premises](../../docs/COMPILER_REFERENCE.md#correctness-boundary).
