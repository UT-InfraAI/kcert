# M1 selected baseline target and invocation admission

Date: 2026-10-03. This document records portable contract assembly and the selected A100 instance.
The checkpoint discussion below records the original assembly state.
Use the [illustrated A100 guide](A100_MODEL_GUIDE.md) and the current status section for subsequent integration.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
Use the [resource model](RESOURCE_MODEL.md) and [attributed invocation model](ATTRIBUTED_INVOCATION_MODEL.md) for their individual conditions.

## Contract assembly

[Baseline.v](../src/spec/target/Baseline.v) combines launch limits, memory layout, barrier requirements, visibility laws, and resource limits.
The record requires the existing proofs of their modeled conditions.
It also requires the layout's index width to equal the launch index width.
A device instance supplies limits that can only restrict the architecture's resource limits.

The executor constructs launch and memory settings directly from the selected contract.
It does not take separate caller-supplied geometry limits, address widths, alignment functions, or barrier capability flags.
The caller supplies the launch shape, body, arguments, allocations, declarations, reservations, and finite schedule.
Existing checks validate these modeled inputs.
At this assembly checkpoint, static body validation was subsequent work.
The completed normalized admission path is described in the [minimum model](MINIMUM_A100_MODEL.md#checked-initialization).

The [A100 assembly](../src/spec/profiles/a100_v0/Baseline.v) uses the implemented launch, NVPTX64 memory, barrier, visibility, and resource instances.
The fragment is `gpu-core-int/v1`.
The profile is `a100-core-int/v1`, and the architecture is `sm_80`.
The selected ABI is `nvptx64-canonical-index64/v1`.
The backend is `nvptx`, and the declared recipe is `nvptx64-static-int-llvm22.1.8/v1`.

These identifiers select the modeled configuration.
The recipe identifies the integer, static-storage configuration with the pinned LLVM version and selected pointer representation.
It does not supply a general compiler adapter or prove lowering correctness.
Actual compiler recipe details and correspondence remain backend integration obligations.

## Bound resource receipt

The receipt check requires exact fragment, profile, architecture, device, backend, ABI, and recipe identities.
It also requires the requested function and binary identity.
All expected identity fields must be nonempty.
A changed identity causes rejection.
The resource check uses the receipt's usage values and the selected device limits.

The binary identity is an opaque identifier in this model.
An external receipt predicate must bind it to actual binary bytes and inspected data.
String equality does not prove a digest calculation, inspection correctness, device identity, or compiler refinement.

Successful admission implies valid launch geometry, resource bounds, complete attributed execution, and scratch retirement.
The returned state contains the completed grid.
The actual trace has a visibility witness for the selected target contract.
The generic theorem uses that contract's laws and does not require an A100-specific rewrite.

## External obligations and remaining gates

Physical target behavior is supplied independently of the source evaluator.
The existing [visibility interface](../src/spec/target/Visibility.v) requires an explicit device conformance premise for physical trace laws.
Compiler refinement, wrapper and ABI correspondence, receipt binding, allocation success, and faithful launch are additional premises.
The target assembly does not discharge these obligations.

At this checkpoint, the public compiler used its fixed-family integer certificate.
Later source integration connects admitted stages, replay, and resource binding to these shared target interfaces.
The runtime inspector remains a separate external component.

The checkpoint adds 13 named results to the assumption audit.
The full audit covers 936 results without global axioms.
The [target regressions](../test/ir/BaselineRegression.v) contain 22 examples.
They reject wrong identities, empty identities, excessive geometry, unavailable dynamic memory, and excessive binary resources.
They also run actual private accesses and shared communication through the assembled target.

```sh
make baseline-regression
make regression
python3 ci/check_assumptions.py
```

The minimum model adds scheduling laws, phase reduction, evaluator correspondence, static validation, and selected normalized AST correspondence.
Finite checked execution does not establish a universal source certificate.
The selected target assembly is a completed foundation within the minimum model roadmap.
The conditional minimum model is complete for the selected integer fragment.

## Current assembly status

The [minimum A100 model](MINIMUM_A100_MODEL.md) now connects these foundations to normalized invocation, universal source families, and conditional native acceptance.
External parser, compiler, ABI, inspection, device visibility, and physical progress correspondence remain explicit premises.
The generic public registry now includes integer operand exchange, elementwise parallelization, and width-four vectorization.
The [source workflow](SOURCE_COMPILER_WORKFLOW.md) documents admission, replay, native build binding, and validation.
The [A100 semantics guide](A100_MODEL_GUIDE.md) separates architecture capacities, selected backend representation, and deployment policies.
