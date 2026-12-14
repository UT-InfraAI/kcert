# Complete-launch admission by construction

Date: 2026-10-07.

The shared compiler constructs complete-launch initialization evidence through proved coordinate and coverage laws.
The runtime checker examines the launch shape, target limits, and body barrier declarations.
The constructor supplies participant evidence without participant enumeration during parallelization admission.

## Formal interface

[`CompleteLaunchInitialization.v`](../src/analyses/base/CompleteLaunchInitialization.v) supplies the shared constructor.
It accepts any checked three-dimensional launch under the supplied portable launch contract.
The constructor has no kernel-specific premise or A100-specific definition.

`complete_launch_initialization` takes checked shape and body premises.
It returns the existing `checked_launch_initialization` record for the materialized complete-launch semantics.
The record retains these obligations:

| Obligation | Shared evidence |
| --- | --- |
| Valid launch contexts | `complete_launch_contexts_checked` |
| Distinct physical owners | `complete_launch_owners_distinct` |
| Exact physical owner membership | `complete_launch_owner_membership` |
| Complete threads within each block | `complete_launch_block_complete` |
| Complete launched grid | `complete_launch_full_grid` |
| Complete represented blocks | `complete_launch_full_blocks` |

`complete_launch_initialization_premises_exact` proves that the shape and body premises are equivalent to existence of the complete-launch certificate.
Every certificate still supplies the existing explicit-list checker obligations.
The constructor therefore retains the existing initialization and execution guarantees.

`check_complete_launch_initialization` checks the shape and body premises and calls the constructor.
Rocq extraction removes the participant proofs.
The extracted checker retains shape and body checks only.
The constructor proof is opaque to avoid participant evaluation during formal computation tests.

The existing explicit-list checker retains its implementation and interface.
Explicit participant lists still require their context, owner, and coverage checks.
The collective executor still constructs thread states when it executes a complete launch.
Its execution cost depends on the participant count.

## Transformation workflow

`loop.parallelize/v1` uses the new constructor during preparation.
Its request schema and generated MLIR remain unchanged.
The existing admission and refinement theorems consume the same certificate type.

The pass still checks source independence, structural correspondence, fresh SSA identities, mapped admission, and safe index arithmetic.
These checks supply premises for shared transformation proofs.
Each accepted candidate obtains universal admission and refinement evidence through the registered pass constructor.
Each kernel supplies source MLIR and a caller contract.
Each application supplies launch parameters.
The new constructor requires no additional kernel proof.

The compiler build identity includes the new proof source.
Rebuild extraction before using the changed checker.
Create new replay records for that compiler build.
Old replay records retain their original compiler identity.

The Python wire still reconstructs admission and replay for each operation.
Session reuse remains subsequent compiler work.
Binary resource checks and external compiler and device correspondence premises retain their existing requirements.

## Validation procedure

Use the pinned environment on the authorized isolated test host.
Run the production proof and API gates:

```sh
make source-public-regression source-pass-regression
python3 ci/check_assumptions.py
```

Run the complete-launch formal gate separately when needed:

```sh
make complete-launch-regression
```

The formal cases include three-dimensional coverage, a portable Index32 contract, invalid launches, missing capabilities, and duplicate barrier sites.
The large formal case admits 2,199,023,254,528 participants without participant enumeration.
The public API cases check four large launches, exact participant metadata, emission, and fresh-session replay.

Measure compiler application time:

```sh
python3 test/compiler/benchmark_complete_launch.py
```

Supply a saved previous executable for a direct comparison:

```sh
python3 test/compiler/benchmark_complete_launch.py \
  --baseline outputs/complete-launch-admission/baseline/source_core
```

The benchmark uses the serial ReLU package and checks identical emission against the saved executable.
It records compiler wall time separately from GPU execution.
It checks fresh-session replay for every proposed launch.

## Validation results

Validation used the existing isolated checkout on `<user>@h100-host`.
The production proof build, source-pass regressions, and 33 public API tests pass.
All 11 complete-launch formal cases pass.
All 77 local integrity tests pass.
The strict audit confirms zero axioms across 2,934 declarations.
The numerical policy retains its 72 exact dependency sets.

Six accepted native artifacts pass fresh-process replay, resource binding, and 48 bounded A100 comparisons.
The comparisons cover integer increment and exact FP32 ReLU behavior.
They include input preservation, inactive output, allocation tails, and special FP32 encodings.

The compiler benchmark records these application times:

| Launch | Participant count | Median application time |
| --- | ---: | ---: |
| `108 × 256` | 27,648 | 0.07506 seconds |
| `1,728 × 1,024` | 1,769,472 | 0.07522 seconds |
| `65,536 × 256` | 16,777,216 | 0.07086 seconds |
| `2,147,483,647 × 1,024` | 2,199,023,254,528 | 0.07098 seconds |

Each median uses three application samples from fresh serial sessions.
Each application includes the current wire's repeated source admission and process startup.
The previous executable takes 55.19985 seconds for one `108 × 256` application sample.
The new median is approximately 735 times faster for that configuration.
Both executables emit identical MLIR bytes for that candidate.
Every new configuration passes fresh-session replay.
These measurements concern compiler preparation, not GPU latency.

The previous executable digest is `9d812efee18f4347a818bc22f46ffc7cceb1698716745e567b76301bfbe0c2ed`.
The new executable digest is `e0a16be9ba77c34e80c5d6713538030d9ce01d47d853dc947ec5ec68e5d8044b`.
The benchmark writes samples and emission digests to `outputs/complete-launch-admission/checker-timings.json`.
Validation outputs remain generated artifacts.
