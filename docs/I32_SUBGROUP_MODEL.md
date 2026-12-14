# Modular integer subgroup execution

This document describes the modular integer subgroup execution model.

[I32Subgroup.v](../src/spec/machine/I32Subgroup.v) models a complete 32-lane
subgroup. Its configuration requires mask `0xffffffff`, clamp 31, and XOR
stages 16, 8, 4, 2, 1. Other masks, clamps, or stage lists refuse execution.
The intended instruction is `shfl.sync.bfly.b32`, using the pinned
[NVIDIA PTX 8.3 specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#data-movement-and-conversion-instructions-shfl-sync).
The model asserts no memory-fence or visibility effect for a shuffle.

Each lane starts with zero accumulation and its ordered term-index list.
An ordinary step consumes one term modulo 2^32. A completed lane can arrive
at its first shuffle while other lanes are still computing. Register exchange
requires all 32 lanes to wait at the same epoch; it reads the peers' registers
from the pre-exchange state. Each lane then executes its own addition and can
arrive at the next epoch while other lanes finish the previous addition.
Lane zero can publish after its last addition while other lanes complete.
Publication is permitted once. No lane exits before its final exchange.

The machine's term function supplies immutable readonly contributions.
Deriving that function from actual source loads and connecting the final
publication to the original epilogue are separate compiler obligations.

## Proved results

- [Arithmetic](../src/analyses/integer/I32SubgroupArithmetic.v): the five-stage
  tree computes the exact modular sum of all 32 partials, for arbitrary Z
  operands and every accumulator bit pattern.
- [Execution](../src/analyses/integer/I32SubgroupExecution.v): reachable states
  preserve the lane program, consumed index prefix, register values, and
  publication value. Every valid unfinished state has an enabled transition.
  Every transition strictly decreases a finite work measure. Complete runs
  exist, all finite maximal runs finish, and every publication has the same
  correct value. Legal action counts are bounded by the initial work measure.
- [Fold refinement](../src/analyses/integer/I32SubgroupRefinement.v): actual
  positive-stride loop index lists match the source partition. Every consumed
  index is in bounds and belongs to its lane. Completed reads cover the whole
  source domain exactly once. Publication, with the original initial value
  added once, equals the scalar modular fold. Empty counts and K remainders
  need no divisibility assumption.

These results do not modify the baseline scalar `ThreadStep` or claim that
arbitrary native instructions refine its executions. The remaining pass must
connect actual readonly source iterations to the term function, prove physical
warp/output ownership and complete byte observations, select the capability,
and connect the printed instructions to this machine. Native compilation,
ABI, hardware, and physical scheduling progress retain explicit conformance
premises.

The [source and launch composition](I32_SUBGROUP_LAUNCH.md) adds physical
ownership, complete byte observations, physical progress, and an actual source
loop bridge. It documents the remaining production obligations separately.

## Validation

Run `make i32-subgroup-model-regression` with the pinned Rocq toolchain.
The dedicated audit checks 83 definitions/results for zero axioms. Eleven
operational examples include counts 0, 1, 31, 32, 33, and 65; signed cancellation
and modular wraparound; early arrivals and publication; missing participants;
bad clamp/tree configurations; and the separation of exchange from addition.
No GPU is needed for this model layer.
