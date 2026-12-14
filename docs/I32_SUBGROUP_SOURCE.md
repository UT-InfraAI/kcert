# Actual source output observations for integer subgroups

This layer continues [the executing launch model](I32_SUBGROUP_LAUNCH.md).
It extracts the actual nested scalar source execution into an ordered chain
of output events and relates the resulting allocation bytes to the completed
subgroup write log. Every event contains its actual source environment,
execution fuel, and memory before and after its output body.

`SubgroupSourceExecution.v` extracts the group, column, and K-loop boundaries
from successful executions of the original structured interpreter. The source
root and row/column prefixes execute normally; the proof preserves their SSA
freshness and binds the actual induction values. `SubgroupSourceCaptures.v`
derives constant and arithmetic bindings from the instructions that executed.
`SubgroupSourceKernel.v` extracts the complete event chain from a whole kernel
execution, deriving root constants from decoded instruction membership and
preserving the caller's group bound. `SubgroupSourceCoverage.v` proves that
flattening the actual rectangular iteration domain produces exactly the
contiguous logical outputs, including empty work.

`SubgroupSourceOutput.v` connects an actual output body to its scalar modular
fold and the original epilogue. Its reduction summary must be derived from
that body's execution; `SubgroupIterationObservers.v` supplies such derivations
for the readonly i32-load sum and checked sixteen-product ternary dot. The
contribution observers use fixed minimal prefix budgets, independent of the
K-loop execution budget. Nonzero initial accumulators are included once.

`I32SubgroupEpilogue.v` executes the original signed-i32-to-FP32 conversion,
the first rounded multiplication, the second rounded multiplication, and the
actual output-index addition. A successful store determines the exact four
encoded bytes and the replacement allocation. `I32SubgroupMemory.v` and
`SubgroupInputSnapshot.v` prove that separated output writes cannot change
weight, activation, or scale observations. Only allocations actually read
need agree. `SubgroupEmptyProperties.v` proves exact execution equality when
explicit false/false integer overflow flags are removed, including nested
loops; requested flags and unsupported controls are refused.

`SubgroupSourceWrites.v` composes the actual output stores and proves complete
allocation equivalence to the canonical output writes. It then composes that
result with the executing subgroup launch's complete write-log theorem.
This accounts for every address, preserving guards and inactive outputs.

The generic composition requires the complete source-form checker to
derive each event's summary, captures, address, immutable observations, and
fixed payload. The [native admission layer](I32_SUBGROUP_NATIVE.md) supplies
those derivations and connects them to the immutable original source and
physical execution. This source-observation layer can also be used separately.

Run `make i32-subgroup-source-regression` with the pinned Rocq toolchain. The
dedicated audit checks 83 declarations and results without axioms. Sixteen
executing regressions cover a complete second source kernel, zero work,
partial/full output groups, a wrapping nonzero carry, exact FP32 epilogue
bytes, input preservation, guards, insufficient observer fuel, and overflow
property refusal. These checks require no GPU.

[Checked native subgroup reduction](I32_SUBGROUP_NATIVE.md) completes the
source-form, caller, physical-execution, and immutable-original admission
connection and describes the registered optimization and its validation.
