# Background

This page introduces the ideas that the rest of the documentation uses.
It is for readers who know CUDA or PyTorch but who have not used MLIR or a proof assistant.
After you read it, you will know what KCert reads, what it checks, and what its proofs say.

## A kernel and its caller

A kernel is a function that executes on a GPU.
Its caller supplies the arguments, the memory allocations and the launch configuration.

For example, an increment kernel reads an integer array and writes each value plus one:

```text
input  = [0, 7, 12, 19]
count  = 3
output = [1, 8, 13, previous_output[3]]
```

The active count controls which elements the kernel processes.
The array capacity controls how many elements the view can address.
These two quantities can be different.
A correct compiler must preserve the active results, the inactive elements and the bytes after the end of the view.

## MLIR operations and dialects

KCert reads kernels as [MLIR](https://mlir.llvm.org/).
MLIR represents a program as typed operations, blocks and regions.
A dialect groups related operations under a prefix:

| Dialect | Supplies |
| --- | --- |
| `arith` | Integer and floating-point arithmetic |
| `memref` | Typed views of memory, with loads and stores |
| `scf` | Structured control flow, such as `scf.for` loops |
| `gpu` | Device modules, kernel functions and GPU coordinates |

This loop body loads a value, adds one and stores the result:

```mlir
%x = memref.load %input[%i] : memref<4xi32>
%y = arith.addi %x, %one : i32
memref.store %y, %output[%i] : memref<4xi32>
```

`memref<4xi32>` is a view of four `i32` elements with an identity layout.
Each element occupies four bytes.
The [MLIR structure tutorial](https://mlir.llvm.org/docs/Tutorials/UnderstandingTheIRStructure/) explains the general representation.

!!! note "Current intake"
    The public compiler accepts static rank-one views.
    A multidimensional calculation uses a rank-one view with an explicit linear index.
    See [supported features and limits](../reference/support.md) for the current scope.

## SSA values and regions

SSA means *static single assignment*.
Each value name, such as `%x`, has exactly one definition in its scope.
Values do not change; memory bytes can change many times.

A region contains instructions and a terminator.
A loop has a nested region for its body, and the induction variable is available in that body:

```mlir
%lower = arith.constant 0 : index
%step = arith.constant 1 : index
scf.for %i = %lower to %n step %step {
  // Instructions can use %i here.
}
gpu.return
```

The upper bound of `scf.for` is exclusive.
For `n = 4`, the loop executes at indices 0, 1, 2 and 3.
A caller contract usually gives an inclusive bound, such as `0 <= n <= 4`.
This difference is important when the compiler checks memory accesses.

A loop can also carry an SSA value from one iteration to the next through block arguments and `scf.yield`.
Serial accumulators use this form.

## Bytes, views and aliases

The model stores bytes in allocations.
An allocation has an identity, a size, an address, permissions and a liveness state.
A memref view identifies an allocation and an element-to-address mapping.

In a zero-offset `i32` view, element 2 occupies the byte interval `[8, 12)`.
Storage is little-endian, so the integer `1` has the bytes `[1, 0, 0, 0]`.

- A load requires initialized bytes across the full interval that it reads.
- A store requires live, writable, aligned memory inside the declared bounds.

Aliasing occurs when two views refer to overlapping bytes.
A serial in-place update can be correct, but a parallel version must prove that no other iteration reads or writes those bytes.
A contract can declare that two arguments use separate allocations.
Many parallel transformations use that declaration as their independence premise.

## GPU coordinates and work ownership

A GPU launch is a grid of blocks, and each block contains threads.
Both have three dimensions in the model.

For a launch of two blocks of eight threads, a grid-stride mapping computes:

```text
owner  = 8 * block_id.x + thread_id.x
stride = 2 * 8 = 16
```

Owner 0 processes indices 0, 16, 32 and so on.
Owner 1 processes indices 1, 17, 33 and so on.
Each thread stops when its index reaches the loop bound.
Division and remainder laws prove that each source index has exactly one owner.

The compiler represents a complete launch symbolically, by its dimensions and its coordinate lookup.
It does not build one record for each physical thread.

## Contracts, admission and refinement

These three terms appear on almost every page.

Caller contract
:   A JSON description of the callers that the compiler must handle.
    It states scalar bounds, memory permissions, alignment, initialized bytes and allocation separation.
    See [caller contracts](contracts.md).

Admission
:   A proof that the source kernel executes completely and safely for *every* caller that the contract permits.
    A witness, which is one concrete caller, shows that the contract is not empty.
    See [admission and refinement](admission.md).

Refinement
:   A proof that a transformed kernel preserves the observable behavior of the kernel before it.
    Refinements compose, so the final candidate refines the original source.

A transformation theorem has premises, such as "the iterations are independent".
Each time you apply a pass, the compiler checks those premises against the current program and the unchanged contract.

## Proof certificates and extracted checking

A certificate is a record that contains data and proofs of stated properties.
For example, a pass step contains the new program, its admission evidence and its refinement proof.

The proofs are in [Rocq](https://rocq-prover.org/) (formerly Coq).
Rocq *extraction* produces executable OCaml from the checked definitions.
The proofs are erased from the executable, but the checker still follows the proved construction.

The public interface is sealed.
You select pass names, program sites and parameters.
You cannot construct a candidate directly or skip a check.

## Model correctness and native execution

The proofs are about a *model* of the program and the GPU.
The model includes explicit target contracts for architecture limits, memory rules, numerical behavior and progress.

A native binary also depends on software and hardware outside the proofs:
the MLIR parser, the printer, LLVM, `ptxas`, the CUDA driver and the device.
KCert records each of these in a build receipt and runs native comparisons on selected callers.
These checks find errors, but they are not proofs.
The [trust boundary](trust-boundary.md) lists exactly what is proved, what is checked and what is assumed.

## Next steps

- Run the [quickstart](../get-started/quickstart.md) to see these ideas in one compiler session.
- Read [caller contracts](contracts.md) to write the conditions for your own kernel.
- Read the [GPU execution model](execution-model.md) for the machine rules behind legality.
