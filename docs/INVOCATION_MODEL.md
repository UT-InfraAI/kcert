# M1 typed internal kernel invocations

Date: 2026-10-03. This document records caller argument binding and complete internal launches without static scratch attributions.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [complete launch model](LAUNCH_COVERAGE_MODEL.md) for participant coverage.

## Shared runtime representation

[RuntimeBinding.v](../src/spec/ir/RuntimeBinding.v) supplies scalar and ranked memref runtime types, bindings, and environments.
The structured interpreter exports these shared definitions.
[KernelArguments.v](../src/spec/machine/KernelArguments.v) uses them for typed parameter checks.
This representation permits later memref carried values without a dependency on the invocation implementation.
It does not yet add memref results to structured control flow.

Each declared parameter has an SSA identity and a runtime type.
Argument attachment pairs the declared parameters with actual caller values.
The exactness theorem preserves the parameter signature and the actual value list.
The attachment function rejects different list lengths.
The typed checker also rejects duplicate parameter identities.

Scalar parameters require their declared scalar type and a canonical bitvector value.
Poison cannot enter as a caller scalar argument.
Memref parameters require live global allocations, valid descriptors, allocation bounds, and compatible declared constraints.
Ordinary aliased parameters can share one allocation and canonical mapping.
Uninitialized output buffers can enter as arguments; actual loads still require initialized bytes.

The argument table constructs the complete initial argument environment.
Each declared identity has its exact supplied binding.
Identities absent from the table have no binding.
The environment lookup theorem supplies a valid declared type for every bound value.

## Invocation and checked execution

[Invocation.v](../src/spec/machine/Invocation.v) checks the complete caller allocation table and requires global caller allocations.
It attaches and checks actual argument values against the declared signature.
It constructs every participant with the same argument environment and common body.
The full-launch initializer then checks geometry, owner uniqueness, all grid participants, and barrier declarations.

Successful initialization retains the selected settings and complete caller memory.
The thread correspondence theorem records the exact common initial control state and argument environment.
It also records each supplied context, an empty wait state, and the initial barrier generation.
Caller mapping coverage and allocation separation follow from the finite table checks.

The checked execution function runs the actual collective trace interpreter.
It requires all threads to finish and checks the resulting byte trace.
It rejects an unordered conflict or an invalid recorded byte observation.
Successful execution preserves full launch coverage and supplies a target-visibility witness for the modeled contract.
The witness does not establish physical device conformance.

These functions support internal invocations without static scratch attributions.
They do not accept preinitialized workgroup or private memory from the caller.
Scratch attributions need a separate allocation and environment extension relation.
An external MLIR function, caller ABI, and physical launch must still correspond to the internal invocation.
A successful finite schedule proves one invocation, not universal source admission or progress for every fair schedule.

## Validation and remaining obligations

The checkpoint adds 23 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [invocation regressions](../test/ir/InvocationRegression.v) contain 26 examples.
They check argument arity, types, poison, duplicate identities, aliases, live allocations, declared extents, caller separation, and exact initial environments.
They also execute a supplied-value store and reject uninitialized reads, forbidden writes, conflicting writes, and incomplete schedules.

```sh
make invocation-regression
make regression
python3 ci/check_assumptions.py
```

Add static scratch attributions with freshness, ownership, uninitialized contents, and complete invocation lifetime.
Complete resource checks, semantic scheduling laws, phase reduction, and evaluator correspondence.
Complete static validation and external AST correspondence before minimum model completion.
