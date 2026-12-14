# M1 target visibility laws

Date: 2026-10-03. This document records per-byte visibility laws for the selected integer subset.
Use the [ordering model](ORDERING_MODEL.md) for conflicts and logical happens-before.
Use the [canonical binding model](ADDRESS_BINDING_MODEL.md) for virtual addresses and ordinary aliases.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.

## Scope and interfaces

| Module | Responsibility |
| --- | --- |
| [ReadFrom.v](../src/spec/machine/ReadFrom.v) | Byte sources, causal visibility, latest-write proofs, and a constructive sequential witness |
| [ReferenceVisibility.v](../src/spec/machine/ReferenceVisibility.v) | General reference memory correspondence and whole-trace target witnesses |
| [TraceValues.v](../src/spec/machine/TraceValues.v) | Recorded value checks and typed read reconstruction from visible bytes |
| [target/Visibility.v](../src/spec/target/Visibility.v) | Portable visibility contracts and an explicit device conformance premise |
| [a100_v0/Visibility.v](../src/spec/profiles/a100_v0/Visibility.v) | The selected A100 causal visibility specification |

The shared modules do not import a GPU profile or test fixture.
Target traces and read sources are supplied independently of the source evaluator.
The target relation does not call that evaluator.
The contracts apply to non-atomic accesses through canonical mappings.
They do not specify all PTX executions.

## Causal visibility

Each recorded read byte has an initial-memory source or a source write event.
A write source must cover that byte in the same memory domain and supply the recorded byte value.
It can have a different access width or allocation identifier.
Allocation validity and separation remain separate admission conditions.

A read cannot use a write that happens after it in causal order.
If another write happens before the read, the source cannot happen before that write.
An initial-memory source is permitted only when no write to that byte happens before the read.
A missing initial byte cannot supply a value.

On a trace without unordered conflicts, these conditions determine each read byte.
The source is the latest preceding write to that byte, or its initialized value when no write precedes the read.
The proof accounts for each byte separately.
Thus an ordered narrow write can change one byte of a later wider read.
The theorem applies to every source assignment that satisfies the causal laws.

Causal visibility alone does not establish race freedom.
A regression permits an initial value for a read with an unordered write from another block.
The conflict checker rejects that trace for baseline admission.
This distinction keeps program conditions separate from target guarantees.

## Constructive witnesses

A sequential byte witness scans the event prefix before each read.
For each byte, it selects the latest covering write or the initial byte.
The implementation uses recorded events and allocation cells.
It does not execute the source program.

The sequential visibility checker compares every recorded read byte with this witness.
It rejects missing recorded bytes, unavailable initial bytes, future values, and stale values.
Its soundness theorem gives sequential byte visibility.
Sequential byte visibility supplies an explicit causal source assignment.

Every visibility contract must admit this constructive witness for traces with sequential byte visibility.
This requirement prevents an empty admitted relation from satisfying the contract.
A stricter sequential specification demonstrates reuse of the shared laws across different target relations.
The witness requirement concerns the modeled relation; it does not prove device execution or progress.

## General reference correspondence

A reference trace with valid events and separated allocation objects has sequential byte visibility.
The proof applies to all traces, access widths, byte values, owners, and target memory configurations in the model.
It does not require race freedom for the byte correspondence.
Its trace premise identifies an actual reference execution relation.
It constructs visibility witnesses from that supplied trace derivation.

The proof first shows that stores keep headers and allocation separation unchanged.
A covering write byte must belong to the same allocation as the valid read byte.
The byte update then agrees with the independent physical-interval witness.
Read-prefix proofs connect recorded bytes to that update sequence.

The resulting theorem constructs a witness admitted by every portable visibility contract.
The actual collective trace driver inherits this result for each successful run over separated allocations.
Program admission must still establish safety, uniform participation, and ownership for every permitted input and execution.
The theorem does not give physical device conformance or scheduling independence.

Allocation separation is necessary for this correspondence.
A negative example gives two allocation objects the same modeled physical range but different cells.
The reference store changes one object, while the independent physical-byte witness also covers the other object.
The byte observations then differ, even with thread program order.
Canonical binding admission rejects these overlapping objects.

## Typed observations

A load result must equal the typed value decoded from its recorded bytes.
A store must record the bytes encoded from its supplied integer value.
The target memory configuration selects the byte order.
Poison cannot supply a recorded load result or store value.

The event value checker verifies these conditions, including the scalar type associated with the access width.
Its soundness and completeness theorem applies to this value-consistency predicate.
The whole-trace checker applies the condition to each memory event.
Publication events have no scalar value.

All faithful reference traces have consistent recorded values.
With allocation separation, each reference read reconstructs its typed value from the independent byte witness.
For a target trace, causal visibility and the absence of unordered conflicts give the same result.
That theorem also requires value consistency and the full recorded byte count.
An explicit device conformance premise can supply the visibility condition.

The value checker does not validate allocation bounds, permissions, byte counts, or scalar ranges.
Regressions show that short byte lists and an out-of-range store value need separate rejection checks.
The value checker also does not validate publication origins or external operation correspondence.
Complete target trace admission must combine these conditions.

## A100 specification and external obligations

The A100 instance admits traces that satisfy the selected causal visibility relation.
Its law proofs establish latest-byte observations and constructive witnesses.
They do not establish physical hardware conformance.

The specification follows the [PTX causality rules](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#causality).
Those rules prohibit causal future sources and sources older than a preceding write in coherence order.
The minimum subset excludes unordered conflicts and different virtual mappings of the same bytes.
[PTX mixed-size race limitations](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#limitations-on-mixed-size-data-races) remain outside this subset.

`visibility_conforms` connects an independently supplied device trace relation to a visibility contract.
It requires a permitted read-source assignment for each device trace.
With this premise and the absence of unordered conflicts, the shared theorem derives sequential byte visibility for the device trace.
Compiler preservation, event fidelity, invocation binding, address translation, and progress remain separate obligations.
The standalone visibility checker does not validate publication origins.

## Validation and next work

The checkpoint adds 26 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [visibility regressions](../test/ir/VisibilityRegression.v) contain 23 examples.
They cover mixed-width aliases, stale reads, future sources, initialization, race rejection, and actual block communication.
They also show that two different target relations use the same portable proofs.

```sh
make visibility-regression
make reference-visibility-regression
make trace-values-regression
make regression
python3 ci/check_assumptions.py
```

The correspondence checkpoint adds 16 named results to the audit and 12 [reference visibility examples](../test/ir/ReferenceVisibilityRegression.v).
They include real mixed-width accesses, whole-trace witnesses, and the necessary allocation-separation condition.

The typed observation checkpoint adds nine results to the audit.
The [trace value regressions](../test/ir/TraceValuesRegression.v) contain 21 examples.
They test actual mixed-width accesses, block communication, byte order, poison, false values, and necessary admission conditions.

The [byte-trace checker](BYTE_TRACE_ADMISSION.md) now combines bounds, values, mappings, conflict checks, and the visible-byte witness.
Publication provenance, launch owners, and full caller coverage remain separate obligations.

Next, complete trusted target trace admission and connect it to invocation checks.
Complete scheduling laws, thread-state commutation, phase reduction, and progress for every maximal fair execution.
Complete invocation, static validation, evaluator correspondence, and the remaining A100 instances before model completion.
