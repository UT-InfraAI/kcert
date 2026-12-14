# Pack independent FP16 or BF16 arithmetic

`floating.pack_half2` groups two adjacent strict adds or two adjacent strict
multiplies. Both operations use the same format, either FP16 or BF16. The pass has version 1. It accepts one source path and empty
integer and string parameter lists.

For example, this source has two independent results:

```mlir
%low = arith.mulf %x0, %y0 : f16
%high = arith.mulf %x1, %y1 : f16
```

The reference model still executes these two scalar operations in this order.
The candidate stores them in one typed macro. Its native form packs the inputs,
runs packed arithmetic, and extracts the two result lanes. FP16 uses
`mul.rn.f16x2` or `add.rn.f16x2`. BF16 uses `fma.rn.bf16x2` with a neutral
operand for the requested operation.
The [reviewed target contract](../../../docs/FP16_PACKED_ARITHMETIC_CONTRACT_PROPOSAL.md)
requires each lane to follow the existing scalar FP16 result law.

```python
from runtime.search.source_structure import emitted_operation_paths

site = emitted_operation_paths(compiler.emit(), "arith.mulf")[0]
compiler.apply(compiler.propose("floating.pack_half2", site))
mlir, receipt = compiler.artifact()
```

The selected instruction and the next instruction must have the same operation
and floating types. The second operation cannot read the first result. For example,
`%high = arith.mulf %low, %y1 : f16` fails that check. The typed decoder checks
fresh result names and existing input names. Nonempty fast-math flags are refused.

The checked source consumer handles serial programs. The owned-stage consumer
also handles current compiler-owned stages when the scalar expansion is equal
to the current decoded kernel. It transfers the current launch certificate,
caller domain, and numerical history through that equality. This consumer does
not need a new per-kernel proof. Generic legacy mapped stages still use their
existing source-step checks.

The target must enable packed arithmetic for the format and the scalar nearest-even add
and multiply modes. The native printer refuses the macro if that capability is
absent. Arithmetic NaNs use the existing scalar result relation. Memory transport
keeps actual stored bits. FP32 carries and the selected output policy stay equal
to the current stage.

## Shared files

- `Rewrite.v` checks and groups the two normalized operations.
- `Extension.v` connects the shared serial source-step checker.
- `../../core/OwnedHalf2Rule.v` supplies the owned-stage rule for exact transport.
- `../../spec/ir/NormalizedPackedHalf.v` defines the scalar reference expansion.
- `../../spec/ir/NormalizedMacro.v` supplies the macro decoder interface.
- `../../analyses/rewrite/NormalizedBodyEdit.v` supplies finite edits inside structured regions.
- `../../emit/TargetMacroPrinter.v` checks target capabilities and caller metadata.
- `../../test/compiler/test_fp16_half2_source_api.py` tests public acceptance,
  refusal, replay, and typed native emission.

The native syntax probe and finite A100 checks support target conformance.
The external compiler and hardware remain explicit conformance premises.

## AWQ integration

The registered AWQ fusion creates two private worker scopes. Each scope contains
one FP16 scale multiply. These operations are independent, but they are not
adjacent in one scope. The current packer therefore cannot combine them directly.
A shared scope and scheduling transformation must expose them first. A successful
standalone half2 test does not establish a packed AWQ performance gain.
