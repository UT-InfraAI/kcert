# M1 block barrier arrivals and release

Date: 2026-10-03. This document records the collective reference execution of the selected `gpu.barrier` subset.
The [interleaving model](INTERLEAVING_MODEL.md) supplies physical threads, continuations, and reference byte memory.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope and modules

The model supplies one common internal body to all listed participants.
Each represented block must contain every physical thread in its launch block shape.
Each thread has its own SSA environment.
The model checks barrier declarations and static site uniqueness before execution.

| Module | Responsibility |
| --- | --- |
| [target/Barrier.v](../src/spec/target/Barrier.v) | Capability data, capability checks, and the selected operand-free and result-free declaration |
| [machine/Barrier.v](../src/spec/machine/Barrier.v) | Block coverage, dynamic occurrences, arrivals, waiting threads, releases, publication events, and schedule checks |
| [a100_v0/Barrier.v](../src/spec/profiles/a100_v0/Barrier.v) | A100 capability data and its consistency proof |
| [StructuredIR.v](../src/spec/ir/StructuredIR.v) | Internal barrier instruction; noncollective evaluation rejects this instruction |

The selected [MLIR barrier definition](https://raw.githubusercontent.com/llvm/llvm-project/llvmorg-22.1.8/mlir/include/mlir/Dialect/GPU/IR/GPUOps.td) specifies workgroup synchronization and visibility of earlier memory accesses.
It has no SSA operands or results.
The internal declaration rejects extra operands, result types, and properties.
Its site identifier is internal metadata.
It is not an MLIR property or a native PTX barrier resource identifier.

The model does not extend the executable integer registry.
It does not complete M1, M2, or the A100 baseline.

## Participant coverage and static checks

Initialization checks launch limits, launch binding, coordinate bounds, and unique physical owners.
It then checks full local thread coverage for each represented block.
Coverage uses the launch block volume and every linear local identity from zero through volume minus one.
Owner identities use binary natural numbers.

The check examines the supplied participant list.
It does not enumerate the full launch grid.
The coverage check enumerates only the length of the supplied local owner list.
An empty participant set has no represented blocks.
Successful initialization of that set does not prove full grid coverage.

Barrier checks visit both conditional branches and every loop body.
They reject malformed barrier declarations in untaken branches and duplicate static sites.
These checks do not validate all instructions, SSA types, or external MLIR structure.
Caller environments and allocation ownership still need an invocation contract.

## Dynamic occurrences and arrivals

Each barrier occurrence has three fields:

- Its unique static site identifier.
- Its active loop induction values, with the innermost loop first.
- Its thread generation counter.

An arrival records the occurrence and the continuation after the barrier.
It does not change memory or execute the region after the barrier.
The thread waits until a block release clears its wait state.
An attempt to advance a waiting thread gives a blocked outcome.

The loop values distinguish skipped occurrences at one static site.
The generation counter distinguishes successive releases.
Nested loops keep every active induction value in the occurrence.
This matching rule restricts the accepted program subset.
It can reject a physical program whose threads meet one barrier site with different induction values.
Such rejection does not prove that the hardware program has undefined behavior.

## Block release and reference publication

A release action selects a waiting participant and derives its physical block identity.
Every participant in that block must wait at the same site, loop context, and generation.
The check also examines full block coverage and the necessary capability data.
Threads in other blocks do not participate in that release.

On success, the release resumes every waiting thread in the block.
It clears their wait states and increases their generation counters.
It adds a publication event with the block, occurrence, and all block owners.
The event list stores the newest event first.
The release does not change the byte-memory state.

Reference stores update byte memory immediately.
Publication records an ordering boundary for later visibility and ownership proofs.
It does not model cache operations or prove physical memory visibility.
Release keeps the byte representation of earlier reference writes.

An early release gives a blocked outcome, including when another thread can still advance.
Different sites, different loop occurrences, or missing arrivals also prevent release.
The baseline keeps early-exited threads in the participant set.
It does not use the [PTX non-exited-thread rule](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#parallel-synchronization-and-communication-instructions-bar).
This choice keeps the selected whole-block discipline in the [compiler contract](COMPILER_CONTRACT.md).

An incomplete supplied schedule gives exhaustion.
Neither that outcome nor an early release proves deadlock.
Fair scheduling, maximal progress, and kernel termination are open obligations.

## Target data and external guarantees

The selected operation needs block barrier support, workgroup visibility, and global visibility.
The A100 instance sets all three capability fields to true.
Its consistency lemma proves those values in the model.
It does not prove that a physical device or compiler satisfies the visibility laws.

[CUDA 12.3.2 synchronization functions](https://docs.nvidia.com/cuda/archive/12.3.2/cuda-c-programming-guide/index.html#synchronization-functions) describe block participation and earlier global and shared-memory visibility for `__syncthreads()`.
These documented guarantees guide the selected contract.
The model does not accept a workgroup-only guarantee as a substitute for the selected operation.
Shared transformation proofs still need semantic target laws as premises.
Capability flags alone cannot prove a legality premise.

The current internal initializer accepts explicit capability data for model execution.
It is not a sealed source-admission API or a proof of `TargetSatisfies`.
Future admission must bind the selected target instance, semantic laws, and external conformance assumptions.
Compiler refinement must connect modeled publication events to the selected target synchronization behavior.

## Proofs, validation, and next work

This checkpoint adds thirty-five named results to the assumption audit.
They cover declaration checks, occurrence equality, block coverage, arrival behavior, release guards, publication, state preservation, and successful schedule completion.
The enabled-release theorem assumes matching arrivals, full coverage, and the capability checks.
It does not prove eventual arrival or fair execution.
The full audit covers 936 results without global axioms.

The [barrier regressions](../test/ir/BarrierRegression.v) contain 33 examples.
They cover full and partial participation, malformed declarations, skipped occurrences, nested loops, early exits, independent block releases, and shared-memory communication.
They also check large binary grid identities and stale generation rejection.
The communication example proves observations in reference memory.
It does not admit a new hardware kernel.

```sh
make barrier-regression
make regression
python3 ci/check_assumptions.py
```

The [access-event model](ACCESS_EVENT_MODEL.md) connects actual bytes and memory effects to thread transitions and chronological release publications.
The [ordering model](ORDERING_MODEL.md) proves logical happens-before, checked byte conflicts, phase ownership, stable reference reads, and disjoint write commutation.
Use the [visibility laws](VISIBILITY_MODEL.md) with legal publication origins and universal program conditions.
Prove device conformance and the target-dependent reduction to phase execution.

Prove full continuation correspondence with the hierarchical evaluator.
Complete static validation, external AST correspondence, full launch coverage, invocation binding, and trusted target admission.
Keep device and compiler refinement explicit during those changes.
