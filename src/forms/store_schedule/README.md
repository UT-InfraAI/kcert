# Store scheduling

`memory.store.sink/v1` moves one store past the next primitive instruction.
Use it on a checked serial source, before GPU mapping.
The same pass accepts sites inside nested serial loops.

## Example

This source loads a value, writes it, and then loads a second input.

```mlir
%left = memref.load %a[%index] : memref<8xf16>
memref.store %left, %out[%index] : memref<8xf16>
%right = memref.load %b[%index] : memref<8xf16>
%result = arith.mulf %left, %right : f16
memref.store %result, %out[%index] : memref<8xf16>
```

The contract contains a separation clause for `%b` and `%out`.
Their argument positions are one and two.

```json
{"separations": [[1, 2]]}
```

Apply the pass to the first store, at path `[1]`.

```python
compiler.apply(compiler.propose("memory.store.sink", [1]))
```

The candidate begins with these instructions.

```mlir
%left = memref.load %a[%index] : memref<8xf16>
%right = memref.load %b[%index] : memref<8xf16>
memref.store %left, %out[%index] : memref<8xf16>
%result = arith.mulf %left, %right : f16
memref.store %result, %out[%index] : memref<8xf16>
```

Move the same store past the multiplication at its new path `[2]`.
This move needs no allocation-separation clause.
Multiplication uses SSA values and does not access memory.

```python
compiler.apply(compiler.propose("memory.store.sink", [2]))
```

The final order is load, load, multiply, store, store.
The stored SSA operands and all arithmetic attributes remain unchanged.
The proof keeps the exact final memory, including inactive cells and unrelated allocations.

## Checked premises

| Crossing | Required evidence |
| --- | --- |
| Scalar integer, floating-point, or GPU-identity computation | Memory-independent instruction semantics and preservation of existing SSA bindings |
| Load through a caller parameter view | Parameter positions from the source signature, a contract separation clause, and preserved actual view bindings |
| Another store, loop, branch, barrier, or transport node | Further transformation support is required |

The pass checks allocation separation for every caller in the contract.
A witness with separate buffers is insufficient when the contract has no separation clause.
The clause can list the argument pair in either order.
Read-only inputs can alias each other.
A pure crossing also permits aliases between the input and output when source admission accepts that caller domain.

The current load rule uses parameter views directly.
A derived cast or subview needs further provenance support in this consumer.
Access success comes from the complete source execution and universal admission.
The checker compares the remaining decoded instructions and loop metadata.
It checks universal admission again for the candidate.

## Paths and replay

Integer and string parameter lists are empty.
A path selects the store before the move.
For example, `[2, 1]` selects instruction one in the loop at instruction two.
Each successful request moves the store one position to the right.
Update its path before the next request.

Paths count decoded scalar instructions.
An existing FP16 packet occupies twenty-two positions.
The pass retains existing transport nodes and can select later scalar instructions.
It refuses a site inside a transport node.
It also refuses launched source stages.

A fresh compiler session checks every move again during replay.
The receipt retains the original source, contract, numerical policy, and compiler build identity.

## Shared proof files

| File | Purpose |
| --- | --- |
| [StoreScheduling.v](../../analyses/memory/StoreScheduling.v) | Exact local store/pure movement |
| [MemoryInstructionScheduling.v](../../analyses/memory/MemoryInstructionScheduling.v) | Allocation framing and exact local store/load movement |
| [SequenceScheduling.v](../../analyses/rewrite/SequenceScheduling.v) | Complete-execution preservation, repeated moves, prefixes, and typed loop bodies |
| [StoreSchedulingFacts.v](../../analyses/memory/StoreSchedulingFacts.v) | Caller-derived parameter-view and separation premises |
| [StoreSchedulingCheck.v](../../analyses/memory/StoreSchedulingCheck.v) | Checked path, loop metadata, and surrounding source comparison |
| [ForwardSerialRefinement.v](../../framework/ForwardSerialRefinement.v) | Lift forward completion to modeled source-stage refinement |
| [Rewrite.v](Rewrite.v) | Propose a normalized adjacent move |
| [Extension.v](Extension.v) | Recheck admission and construct the public source-step certificate |

These modules have no kernel-specific production imports or added axioms.
Native acceptance retains the external compiler and target correspondence premises.

## Reproduce

```sh
make store-scheduling-regression
python3 test/compiler/test_store_scheduling_source_api.py
python3 study/compiler_requests/awq-dequantization/store-scheduling/reproduce.py
```

The AWQ experiment applies eight moves and grouped-output mapping to both original AWQ sources.
Full packet grouping also needs shared index normalization and mapped packet support.
