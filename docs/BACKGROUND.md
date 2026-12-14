# Background: programs, machines, and proofs

KCert optimizes GPU programs while preserving their modeled behavior.
This chapter introduces the concepts used throughout the manual.
The [integer tutorial](GETTING_STARTED.md) turns these concepts into a compiler session.

## A kernel and its caller

A kernel is a function executed on a GPU.
Its caller supplies arguments, memory allocations, and a launch configuration.
For example, an increment kernel reads an integer array and writes each value plus one.

```text
input  = [0, 7, 12, 19]
count  = 3
output = [1, 8, 13, previous_output[3]]
```

The active count controls which elements the function processes.
The array capacity controls how many elements a descriptor can address.
These quantities can differ.
Correctness must account for inactive elements and allocation tails as well as active results.

## MLIR operations and dialects

MLIR represents programs with typed operations, blocks, and regions.
A dialect groups related operations under a prefix.
`arith` supplies arithmetic, `memref` supplies memory views, `scf` supplies structured loops, and `gpu` supplies device operations.
The official [MLIR structure tutorial](https://mlir.llvm.org/docs/Tutorials/UnderstandingTheIRStructure/) explains the general representation.

Consider this loop-body excerpt:

```mlir
%x = memref.load %input[%i] : memref<4xi32>
%y = arith.addi %x, %one : i32
memref.store %y, %output[%i] : memref<4xi32>
```

The load produces an `i32` value.
The addition produces another `i32` value.
The store changes memory and produces no SSA result.
A type mismatch prevents this instruction sequence from entering the checked representation.

`memref<4xi32>` declares a four-element, rank-one view with an identity layout.
Each element occupies four bytes.
The public compiler currently accepts static rank-one views.
A multidimensional calculation can use a rank-one view with an explicit linearized index.

## SSA values and regions

SSA means static single assignment.
Each value identifier has one definition in its scope.
`%x` and `%y` name values; the stored bytes can change repeatedly.
SSA identifiers therefore describe value bindings while memory describes mutable state.

A region contains instructions and a terminator.
A loop contains a nested region for its body.
The induction variable is available inside that body.
The current public serial fragment uses empty loop yields and a result-free `gpu.return`.

```mlir
%lower = arith.constant 0 : index
%step = arith.constant 1 : index
scf.for %i = %lower to %n step %step {
  // Instructions can use %i here.
}
gpu.return
```

`scf.for` has an exclusive upper bound.
For `n = 4`, this loop executes at indices zero, one, two, and three.
A caller contract can give an inclusive bound `0 <= n <= 4`.
The distinction between those two bounds matters when checking memory accesses.

A loop-carried value passes an SSA value from one iteration to the next through arguments and yields.
Public source admission supports memory updates and typed scalar values across serial iterations.
The [typed-loop guide](TYPED_LOOP_GUIDE.md) shows initial values, body arguments, yields, and final results.

## Bytes, views, and aliases

The model stores bytes in allocations.
An allocation has an identity, size, address mapping, permissions, and liveness state.
A memref descriptor identifies an allocation and an element address mapping.
Different descriptors can refer to the same allocation.

An `i32` element at index two occupies byte interval `[8, 12)` in a zero-offset identity view.
The half-open interval includes bytes eight through eleven.
Little-endian encoding places the least significant byte first.
The integer `1` therefore has bytes `[1, 0, 0, 0]`.

An initialized byte has a defined value.
A source load requires initialized bytes throughout its accessed interval.
A source store requires writable, aligned, live memory within the declared bounds.
The current admission facts require complete static initialization for readable views.

Aliasing occurs when descriptors refer to overlapping bytes.
A serial in-place operation can be legal under an appropriate contract.
A parallel transformation must check whether another iteration can read or write those bytes.
Declared allocation separation supplies one reusable premise for that check.

## GPU coordinates and work ownership

A GPU launch contains a grid of blocks.
Each block contains threads.
Both grid and block coordinates have three dimensions in the machine model.
The current parallelization pass maps work through the x dimension.

For two blocks of eight threads, the pass computes:

```text
owner  = 8 * block_id.x + thread_id.x
stride = 2 * 8 = 16
```

Owner zero processes indices `0, 16, 32, ...`.
Owner one processes `1, 17, 33, ...`.
Each thread stops when its index reaches the source upper bound.
The division and remainder laws prove that each source index has exactly one owner.

The compiler represents a complete launch with dimensions and coordinate lookup.
A symbolic constructor proves participant coverage and validity.
The admission checker can therefore establish coverage without constructing one record per physical thread.
An execution probe still performs modeled work and has a separate runtime budget.

## Contracts, admission, and refinement

A caller contract states which inputs the compiler must handle.
It can require scalar bounds, memory permissions, alignment, initialization, and allocation separation.
The input source defines what those callers compute.

Admission establishes complete modeled execution for every caller allowed by the contract.
For increment, it establishes valid loads, valid stores, defined arithmetic, finite control, and preserved memory framing.
A satisfiability witness establishes that the contract has at least one permitted caller.
Universal admission follows from the shared checker rules and their proofs.

A transformation theorem relates an admitted source to a candidate.
Its premises describe the conditions that make the rewrite legal.
For parallelization, those premises include independent iterations, complete work coverage, and a valid target launch.
Each application checks the premises against the current source and immutable contract.

## Proof certificates and extracted checking

A certificate is a record with data and proofs of stated properties.
For example, a source-step certificate contains a new program, its admission evidence, parameter equality, and observation refinement.
Rocq checks the implementation that constructs this record.

Extraction produces executable OCaml from the checked definitions.
Logical proof fields are erased during extraction.
The remaining checker still follows the proved construction paths.
The sealed API hides internal candidate constructors and accepts transformation data through registered interfaces.

An optimizer selects pass names, sites, and parameters.
A compiler engineer writes reusable checker definitions and soundness proofs when a capability is missing.
A supported kernel package supplies ordinary source and caller data.
The [extension guide](project/contributing.md) explains these responsibilities with examples.

## Model correctness and native execution

The modeled program executes under explicit target contracts.
Those contracts state architecture limits, memory rules, numerical behavior, and progress conditions.
A pass theorem can require a capability supplied by a particular GPU profile.

Native execution passes through external software and actual hardware.
Parsing, conversion, printing, compilation, argument transport, and device behavior each require correspondence premises.
Build receipts record the exact tools, candidate, binary, resources, and launch.
Native comparisons test the recorded binary for selected callers.

The [refinement guide](SOURCE_REFINEMENT_MODEL.md) explains the full guarantee.
The [A100 guide](A100_MODEL_GUIDE.md) connects individual target premises to concrete execution examples.
