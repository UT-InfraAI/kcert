# M1 complete launch coverage

Date: 2026-10-03. This document records full grid checks and preservation through collective schedules.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [launch-context model](LAUNCH_CONTEXT_MODEL.md) for geometry and physical owner identities.

## Complete grid predicate

[LaunchCoverage.v](../src/spec/machine/LaunchCoverage.v) requires a positive grid volume and a complete participant set for every launched block.
Each block must contain every local thread identity from zero through the block volume minus one.
The block count and thread count come from all three launch dimensions.
Physical owner bounds connect valid 3D coordinates to these linear identities.
The context coverage theorem includes every valid context for the selected launch shape.

The previous barrier initializer checked only blocks represented in its participant pool.
It could accept a complete block while omitting another block in the declared grid.
The new full-launch initializer checks every declared block.
It also retains the existing coordinate bounds, unique owners, common body, barrier schema, and unique static barrier sites.

The complete grid checker reflects the grid predicate in both directions.
The predicate supplies coverage, while the existing initializer supplies bounds and uniqueness.
A grid check alone does not establish bounds for additional owners supplied outside the grid.
The complete initializer combines these obligations.
It rejects an empty participant pool for a nonempty launch.

## Initialization and execution laws

Successful initialization retains the selected launch settings and the supplied caller memory.
It also supplies the existing barrier declaration and static-site checks.
The preservation laws use the actual collective transition functions.
Both thread advancement and block release preserve launch coverage.
Every successful finite trace schedule preserves the complete launch predicate.

The model permits independent blocks with their own barrier occurrences.
A block release still requires all of that block's threads to wait at a matching occurrence.
Complete launch coverage does not make a partial barrier arrival valid.
An incomplete finite schedule can still return evaluator exhaustion.
The coverage proofs do not establish fair scheduling, progress, or physical device conformance.

## Validation and remaining obligations

The checkpoint adds eleven named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [launch coverage regressions](../test/ir/LaunchCoverageRegression.v) contain 21 examples.
They include missing blocks, missing threads, duplicate owners, foreign coordinates, changed shapes, and a 64-thread 3D launch.
They also include independent two-block releases, incomplete schedules, and universal coverage preservation laws.

```sh
make launch-coverage-regression
make regression
python3 ci/check_assumptions.py
```

Bind caller arguments and static scratch attributions to the complete participant pool.
Complete scratch freshness, ownership, lifetime, and resource checks.
Prove scheduling, progress, phase reduction, and evaluator correspondence.
Complete static validation and external AST correspondence before minimum model completion.
