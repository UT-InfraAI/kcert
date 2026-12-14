# Generic compiler validation sources

These packages validate the restricted M2 source workflow.
Each package contains only source MLIR, a caller contract, a satisfiability witness, and a pass plan.
The shared admission checker derives the required source evidence.

| Package | Source behavior | Registered pass |
| --- | --- | --- |
| `increment` | Load an i32 value, add one with modular arithmetic, and store it | `integer.add.swap` at path `3/1` |
| `scaled_add` | Multiply an i32 value by a scalar, add another input, and store it | `integer.add.swap` at path `2/3` |
| `bitwise` | Load an i32 value, apply integer XOR with a mask, and store it | Source admission only |

All three sources use one block and one thread.
Their memrefs contain four i32 elements.
The caller permits loop lengths from zero through four.
Readable buffers have initialization across their full static capacity.
The witness allocations contain eight additional initialized tail bytes.

Integer scalar arguments use canonical bit containers.
For example, `4294967295` represents the i32 bits for signed negative one.
The source determines their numerical interpretation.

The common tests run lengths zero, one, and four.
They compare complete initialized caller memory with the extracted original source.
The native tests also exercise the same add pass on two different loops.
The bitwise source adds no production proof module or backend case.

Use the [source workflow guide](../../../docs/SOURCE_COMPILER_WORKFLOW.md) for commands and external premises.
These small serial kernels validate compiler structure.
They have no performance claim.
