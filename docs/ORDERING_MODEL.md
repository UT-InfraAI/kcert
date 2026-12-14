# M1 byte conflicts, logical order, and stable reads

Date: 2026-10-03. This document records ordering laws over faithful reference traces.
Use the [access-event model](ACCESS_EVENT_MODEL.md) for event fidelity and memory effects.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope

| Module | Responsibility |
| --- | --- |
| [Ordering.v](../src/spec/machine/Ordering.v) | Byte conflicts, logical happens-before, checked phase ownership, block independence, and ordered trace execution |
| [StableReads.v](../src/spec/machine/StableReads.v) | Access metadata preservation and actual read stability across nonconflicting writes |
| [MemoryEquivalence.v](../src/spec/machine/MemoryEquivalence.v) | Pointwise memory observations, evaluator compatibility, and disjoint write commutation |

The modules are shared across targets.
They do not import a GPU profile or a test fixture.
They do not extend the executable source registry.
Target visibility and scheduling laws remain necessary for physical execution.

## Conflicts and logical order

Two accesses conflict when their physical intervals overlap in the same memory domain and at least one access writes.
The interval includes the allocation base, relative offset, and full access width.
Adjacent intervals do not overlap.
Different allocation identifiers cannot hide overlapping physical addresses.
Workgroup and private domains have distinct block or thread namespaces.
Read-only sharing does not create a conflict.

Happens-before contains thread program order, completed block publication order, and their transitive closure.
A publication must lie between the two access events in the trace.
Both owners must be listed participants and belong to the publication's block.
A publication before or after both accesses cannot order them.

The proofs show that happens-before is strict and cannot order an event before itself.
They also show that ordered accesses belong to the same block.
Thus a block publication cannot justify conflicting global accesses across blocks.
These laws do not use trace position alone as synchronization.

The checker gives a direct thread or publication witness for each conflicting pair.
Its soundness theorem proves the absence of unordered conflicts.
Within an interval without publications, conflicting accesses must have the same owner.
The block-independence theorem excludes conflicting accesses from different blocks in a checked trace.
The checker is conservative; it does not claim completeness for all synchronization graphs.

## Checked reference execution

`execute_ordered_trace` first executes the supplied collective schedule and checks completion.
It then checks the actual recorded events for unordered conflicts.
A conflicting trace gives `Unsupported "unordered byte conflict"`.
An unfinished schedule keeps the existing exhaustion outcome.
Existing unsupported, undefined, and blocked outcomes keep their meaning.

Success proves completion and the absence of unordered conflicts for that execution.
With a valid initial collective state, success also proves a valid final state.
Publications in this execution come from the existing release driver.
The standalone trace checker does not validate the origin of supplied publication records.

A successful checked trace is evidence for one input and schedule.
It is not a source certificate for all inputs or all permitted schedules.
A program admission proof must establish its conditions universally.
Uniform barrier progress and complete launch coverage remain separate obligations.

## Read stability and write commutation

A reference write changes cells but keeps allocation metadata.
The access-validity theorem keeps other events' bounds, ownership, permissions, alignment, and typed byte conditions valid.
A nonconflicting write keeps an actual read's bytes and decoded value unchanged.
The stable-read theorem extends this result across a reference trace without conflicting writes.
It does not assume that a missing byte is initialized.

Memory equivalence compares allocation presence, domain, base, size, lifetime, permissions, and every cell.
Different cell functions can have the same observations.
Equal bytes with different allocation addresses or permissions are not equivalent.
The proofs use pointwise equality and need no functional-extensionality axiom.

Equivalent memories give equal load outcomes, including failures.
Stores preserve equivalent memory observations and matching failure outcomes.
Actual disjoint writes commute, including writes within one allocation.
This supplies memory laws for later schedule proofs.
Full thread-state commutation and phase reduction remain open.

## Validation and next work

The checkpoint adds 47 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [ordering regressions](../test/ir/OrderingRegression.v) contain 37 examples.
They cover real communication, actual races, partial aliases, allocation bases, domain namespaces, misplaced publications, stable values, and commuting stores.
They also reject false order across blocks and distinguish metadata changes from byte equality.

```sh
make ordering-regression
make regression
python3 ci/check_assumptions.py
```

The [visibility model](VISIBILITY_MODEL.md) supplies semantic target laws and an explicit device conformance premise.
General reference-trace visibility correspondence holds under allocation separation.
Typed read reconstruction and recorded value checks are recorded.
The [byte-trace checker](BYTE_TRACE_ADMISSION.md) combines these laws with access bounds, values, and native mapping checks.

Next, complete trusted target trace admission, invocation binding, and scheduling laws.
Use the reference memory laws to prove thread-state commutation, phase reduction, and progress for every maximal fair execution.
Complete evaluator correspondence, invocation binding, static validation, and the A100 capability instances before model completion.
