# M1 typed memref instruction integration

Date: 2026-10-03. This document records typed region results and view instructions in the internal interpreter and thread machine.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [structured model](STRUCTURED_MODEL.md) and [interleaving model](INTERLEAVING_MODEL.md) for control flow.

## Shared representation and control flow

Runtime types and bindings represent scalars or ranked memrefs.
Region results, loop carried values, branch results, and continuations use this shared representation.
A memref binding contains a descriptor with its existing allocation identity.
It does not copy the allocation or its cells.

[Structured.v](../src/spec/ir/Structured.v) defines one control-flow algorithm with a supplied result checker.
The existing scalar functions specialize that algorithm.
[RuntimeStructured.v](../src/spec/ir/RuntimeStructured.v) specializes it for scalar and memref bindings.
The generic laws cover checked results, loop exhaustion, signed updates, memory framing, and conditional bounded termination.
Scalar binding and type-check compatibility laws preserve the existing scalar behavior.

[RuntimeTypes.v](../src/spec/ir/RuntimeTypes.v) checks binding categories, scalar representations, and memref constraints.
Memref checks use the descriptor assertion rules of `memref.cast`.
They preserve the descriptor when successful.
Runtime result checks permit typed poison scalar data.
Executed poison-producing operations remain outside the source admission contract.
These checks do not establish whole-program definedness.

Each loop iteration and branch uses a local environment.
Only declared results enter its parent environment.
Fresh binding checks reject duplicate result identities.
Physical thread returns remain void.
The hierarchical evaluator can also return typed memref results for internal semantic examples.
External function signature admission remains a separate condition.

## Casts and rank-preserving subviews

[StructuredIR.v](../src/spec/ir/StructuredIR.v) now executes `CastInstruction` and `SubViewInstruction`.
A cast checks the selected element type, memory space, rank, and static descriptor constraints.
A successful cast binds the same descriptor to a fresh result identity.
A failed static assertion gives an undefined outcome.
A type or shape mismatch gives an unsupported outcome.

Subview offsets, sizes, and steps can use static attributes or dynamic index operands.
[MixedOperands.v](../src/spec/ir/MixedOperands.v) resolves these operands without default values.
A dynamic operand must contain a canonical index value.
Missing, nonindex, poison, and noncanonical operands cause rejection.
Static values pass to the existing subview parameter checks.

The subview checks rank, nonnegative offsets and sizes, positive steps, representability, and source ranges.
Its declared result constraints must match the computed descriptor.
The result keeps the source allocation identity, element type, and memory space.
The existing subview address theorem connects its indices to the source byte addresses.
Rank reduction remains outside the selected subset.

View instructions change metadata and leave byte memory unchanged.
They do not load or store cells and produce no memory access events.
An empty view can contain one-past metadata without an access.
Loads and stores still check descriptor admission, allocation bounds, initialization, alignment, permissions, and ownership.
Allocation conformance and canonical physical mappings remain separate admission conditions.

## Validation and remaining conditions

The checkpoint adds 28 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [typed view regressions](../test/ir/TypedViewsRegression.v) contain 28 examples.
They check view assertions, mixed operands, empty views, region scope, mixed carried results, nested control flow, and actual thread traces.
A nested memref alias writes and reads the same four bytes through different descriptors.
Its cast and subview transitions produce no access events.

```sh
make typed-views-regression
make regression
python3 ci/check_assumptions.py
```

The [thread correspondence model](THREAD_CORRESPONDENCE_MODEL.md) now supplies noncollective continuation correspondence.
Complete collective correspondence with justified interference conditions.
Derive progress conditions for the selected language and prove operational phase reduction.
Complete static validation, symbol checks, and normalized external AST correspondence.
The new runtime instructions do not extend the public integer registry or discharge compiler and device conformance premises.

The [static validation model](STATIC_VALIDATION_MODEL.md) now checks internal instruction types, fresh SSA bindings, and nested region scopes.
Normalized external AST correspondence and module declaration checks remain open.
