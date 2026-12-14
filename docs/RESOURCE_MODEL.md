# M1 portable resource checks and A100 limits

Date: 2026-10-03. This document records declared storage checks, binary resource budgets, and device restrictions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Portable contract

[Resources.v](../src/spec/target/Resources.v) separates declared storage requirements from inspected binary usage.
The declared workgroup footprint is the sum of the workgroup attribution byte sizes, counted once per block.
Private declarations do not increase that workgroup footprint.
The checker requires nonnegative declared sizes and a footprint within the selected static capacity.
Attribution layout and owner checks remain necessary.

Binary data supplies registers per thread, allocated registers per block, static workgroup bytes, local bytes, stack bytes, and a function-specific thread ceiling.
The register allocation must cover the logical thread-register product and fit the selected block budget.
The supplied allocation must include physical allocation padding.
The model does not infer that padding from a compiler register request.

The function-specific thread ceiling must admit the selected block size.
Static workgroup usage must fit the selected capacity.
Local and stack usage must be nonnegative and fit their individual bounds.
Their sum must also fit the local-memory bound.
Dynamic workgroup memory must be zero for this baseline.
Launch geometry checks remain separate conditions.

Source byte counts and final binary storage can differ because of padding, elimination, or register promotion.
The checker does not require equality between those counts.
Compiler refinement and allocation correspondence must justify the final storage representation.
Inspection correspondence must bind the supplied resource data to the actual binary, function, device, and launch.
Arithmetic acceptance alone cannot supply that correspondence.

## A100 instance

The [A100 instance](../src/spec/profiles/a100_v0/Resources.v) uses the existing 49,152-byte static capacity and register limits.
Its limits are 255 registers per thread and 65,536 allocated registers per block.
The [CUDA 12.3.2 specification](https://docs.nvidia.com/cuda/archive/12.3.2/cuda-c-programming-guide/index.html#features-and-technical-specifications) gives a 524,288-byte local-memory ceiling per thread.
The model applies that ceiling to local and stack usage together.

The stack policy is 65,536 bytes per thread.
This policy comes from the current inspector.
It is a conservative deployment restriction, not an architecture fact.
The baseline excludes dynamic shared memory and its larger opt-in capacity.

A device instance can restrict every modeled resource limit further.
The restriction checker rejects increases above the architecture contract.
Acceptance under a valid smaller contract implies acceptance under the larger contract.
These laws permit shared legality checks across GPU and device configurations.

Resource limits do not require every block to reside on the GPU at the same time.
They do not predict execution time.
Successful physical allocation and launch remain external obligations.

## Validation and remaining obligations

The checkpoint adds 16 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [resource regressions](../test/ir/ResourceRegression.v) contain 28 examples.
They check static boundaries, zero dynamic memory, register budgets, local and stack bounds, function limits, and tighter device contracts.
They also check padding, compiler elimination, multiple declarations, and grid-independent per-block accounting.

```sh
make resource-regression
make regression
python3 ci/check_assumptions.py
```

The [target assembly](BASELINE_TARGET_MODEL.md) binds these checks to selected contracts and attributed invocation admission.
Connect actual inspection and launch data through explicit external predicates.
The existing runtime inspector retains its current behavior.
Its adapter must supply final allocation and function-specific evidence before use with this general model.
Complete scheduling laws, static validation, and evaluator correspondence before minimum model completion.
