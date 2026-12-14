# Integer addition operand exchange

`integer.add.swap/v1` exchanges the two operands of an admitted integer `arith.addi` instruction.
It preserves complete modeled observations and the serial launch.
The pass has no measured performance claim.

## Request schema and conditions

| Field | Required value |
| --- | --- |
| Name | `integer.add.swap` |
| Version | `1` |
| Stage | `normalized-gpu` |
| Sites | One instruction path, such as `[3, 1]` |
| Integers | `[]` |
| Strings | `[]` |

Paths count instructions from zero and can descend into a loop body.
The selected instruction must be a primitive `arith.addi` with two distinct operand identities.
The candidate must be serial and supported by the shared source admission and region equivalence checks.
Results, types, attributes, static sites, and other instructions retain their existing values.

The rewrite is an operand exchange, including for admitted index addition.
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

package = Path("bench/problems/compiler_m2/increment")
source = (package / "source.mlir").read_bytes()
contract = json.loads((package / "contract.json").read_text())
witness = json.loads((package / "witness.json").read_text())
compiler = Compiler(source, contract, witness, device="m2-a100-test")
before = compiler.emit()

# Top-level loop 3; body instruction 1 is arith.addi.
compiler.apply(compiler.propose("integer.add.swap", [3, 1]))
assert compiler.emit() != before
assert compiler.execute(witness) == compiler.execute_original(witness)

emission, replay = compiler.artifact()
fresh = Compiler(source, contract, witness, device="m2-a100-test")
assert fresh.replay(replay) == emission

# A second fresh proposal exchanges the operands back.
compiler.apply(compiler.propose("integer.add.swap", [3, 1]))
assert compiler.emit() == before
```

The symbolic device label permits modeled checks without a CUDA context.
The selected path applies to this unchanged fixture only.

## MLIR before and after

These are readable loop excerpts from the included increment source.
The printer uses generated SSA names and generic operation syntax.

Before:

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %input[%i] : memref<4xi32>
  %y = arith.addi %x, %one : i32
  memref.store %y, %output[%i] : memref<4xi32>
}
```

After:

```mlir
scf.for %i = %lower to %n step %step {
  %x = memref.load %input[%i] : memref<4xi32>
  %y = arith.addi %one, %x : i32
  memref.store %y, %output[%i] : memref<4xi32>
}
```

## Rocq proof structure

The following block is commented pseudocode, with dependent arguments omitted:

```coq
(* The registered add extension calls the shared operand checker. *)
match rewrite_operand_source "arith.addi" parameters source with
| Some next =>
    match certify_source_step checked next with
    | Some step =>
        (* The certifier rechecks serial admission, signature equality,
           and whole-region execution equivalence.
           The local analysis also checks the selected instruction pair. *)
        match analysis_check instruction_equivalence_analysis
                (before, after) tt tt with
        | WitnessProved => Some step
        | _ => None
        end
    | None => None
    end
| None => None
end.
(* Integer addition commutativity preserves the scalar result.
   Whole-region equivalence preserves execution and complete memory.
   The source_step carries admission and refinement to the candidate engine. *)
```

| Source | Responsibility |
| --- | --- |
| [Add.v](Add.v) | Register the name, version, and stage |
| [Rewrite.v](Rewrite.v) | Select the primitive and exchange its operands |
| [Certification.v](Certification.v) | Combine shared certification and instruction equivalence analysis |
| [SourceStepCheck.v](../../framework/SourceStepCheck.v) | Recheck admission and establish serial stage refinement |
| [OperationQueries.v](../../analyses/base/OperationQueries.v) | Supply the checked instruction equivalence interface |

## Rejections and validation

Wrong paths, non-add instructions, identical operands, or nonempty parameter lists return `unproved-premise`.
An already launched candidate also returns `unproved-premise` through the serial certifier.
Create a fresh proposal after every accepted pass to avoid `stale-candidate`.
See the [pass catalogue](../../docs/VERIFIED_PASSES.md#understand-rejection) for routing errors.

Run the formal and public checks:

```sh
make source-pass-regression source-public-regression
```

[SourcePassRegression.v](../../test/problem/SourcePassRegression.v) checks structural changes and replay.
[test_source_api.py](../../test/compiler/test_source_api.py) checks actual emitted changes, inverse exchange, composition, and rejection cases.
Native correspondence retains the [external premises](../../docs/COMPILER_REFERENCE.md#correctness-boundary).
