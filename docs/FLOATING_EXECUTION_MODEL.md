# Initial scalar floating-point execution baseline

Date: 2026-10-05.
This baseline adds scalar FP16 and FP32 to the shared A100 execution model.
The [admission model](FLOATING_ADMISSION_MODEL.md) specifies formats, operation modes, normalized declarations, and target checks.
The [NaN contract](FLOATING_NAN_CONTRACT.md) specifies permitted arithmetic result differences.

## Shared numerical execution

`spec/machine/FloatingExecution.v` defines `numerical_action` over the existing collective state.
Each reference transition remains permitted.
An arithmetic transition can select a result from `floating_operation_outcome`.
That transition must first pass the existing reference transition and install its fresh result binding.
The transition changes only that arithmetic result binding.
Memory accesses, launch contexts, barrier state, and control structure use the shared machine.
Loads, stores, and selection preserve the selected representation bits.

The relation permits arithmetic NaN differences.
Every non-NaN arithmetic result must match exactly, including its zero sign.
The relation is a conservative permitted-result model.
It does not assert that hardware produces every accepted NaN representation.
An independent instruction refinement premise can specify a smaller native result set.

The structural weight decreases for every numerical transition.
A positive initial state cannot have an infinite numerical execution.
A source coupling supplies local safety and preserves completion.
Those source proofs imply that each maximal numerical execution finishes.
Reference executions are included in numerical execution.

Numerical execution also preserves the shared reference byte-trace relation.
The selected arithmetic bits flow into later memory events.
A source family must prove phase order for every numerical execution prefix.
`floating_family_trace_admitted` then proves admission of each actual byte trace.
Correct final values alone do not satisfy this source obligation.

## Typed output observations

`spec/problem/FloatingObservation.v` defines typed output slots.
Each slot identifies its allocation, byte offset, and FP16 or FP32 format.
Declare a slot only when its result specification permits the numerical relation.
Keep exact floating-point outputs outside this slot list.
The observation decodes the complete stored value at each slot.
It applies `floating_result_equiv` to that value.
Allocation presence and headers must match exactly.
Every byte outside the declared slots must match exactly.

The observation is symmetric and transitive.
Exact byte-memory equivalence implies the observation when the output values are defined.
Typed encoded writes preserve actual selected bits and satisfy the observation for permitted results.
The observation does not exempt arbitrary bytes that resemble a NaN.
A source proof must justify its output slots and any aliased descriptors.
An integer observer of a NaN payload requires a separate correctness proof.

## Scalar FMA validation family

`bench/problems/fma_scalar/` supplies a nonempty source family for each format.
Its input contract permits every valid representation of three FP16 or FP32 scalar operands.
The family uses nearest-even FMA with one final rounding step.
It stores one result and returns.
The launch has one block and one thread.
The output allocation contains one scalar element and one protected trailing byte.
Its index parameter is zero.

The source contract has no execution-success or evaluator-fuel premise.
A checked binary resource request remains a separate target condition.
Normalized declarations decode to the shared FMA and store instructions.
Initialization retains the exact parameter types, allocation table, and launch context.
The source proofs establish safety, descriptor injectivity, phase order, finite execution, and completion.

The numerical coupling follows these states:

1. The operands and initial memory are equal.
2. The arithmetic result satisfies the permitted result relation.
3. The store preserves the selected result bits.
4. The finished memories satisfy the typed output observation.

For finite results, the stored result equals the reference bits.
For arithmetic NaNs, the stored representation can differ within the permitted class.
The allocation header and trailing byte remain exact.
`fma_permitted_result_execution` constructs a complete modeled execution for each permitted result.
`fma_all_numerical_results` proves correctness for every maximal modeled execution.

The two MLIR files give readable source examples.
Their parser-to-normalized correspondence remains an external obligation.
The formal normalized declaration proofs do not supply that parser proof.
The resource receipt used by regression tests is a formal fixture.
It is not evidence from binary inspection.

## Conditional native acceptance

`spec/problem/FloatingSource.v` connects numerical execution to the shared normalized source-family interface.
`spec/acceptance/FloatingContracts.v` states independent external execution relations.
The native acceptance theorem requires parser, serializer, wrapper, ABI, compiler, inspection, device-instruction, and visibility conformance.
The fair-run theorem also requires physical progress.
`bench/problems/fma_scalar/Acceptance.v` specializes acceptance to the proved A100 FMA family.

All these conformance obligations remain explicit premises.
A target identifier, capability check, resource receipt, or source proof does not discharge them.
The model therefore supplies conditional native acceptance.
It does not supply a proved LLVM, CUDA driver, or hardware implementation.

## Completion boundary

The initial conditional integer and scalar FP16/FP32 model is complete for its declared fragments.
The integer registry remains the executable public optimization registry.
The FMA family is a formal model validation family.
New floating-point public intake, replay, emission, and native binary validation remain separate integration work.

BF16, packed quantization, warp collectives, MMA, and asynchronous copies remain optional capabilities.
Add each capability with explicit requirements and law proofs.
Use real kernel optimization to develop further legality theorems.
Keep workload packing and quantization formats in workload specifications.

## Validation and proof audit

The checkpoint adds 168 strict audit entries.
The strict audit checks 1,692 entries without global axioms.
The numerical audit retains 72 entries and their exact recorded dependency sets.
The four approved mathematical foundations remain confined to the separate numerical audit.

The execution regression has 21 examples and one checked resource-request lemma.
Its formal receipt tests target admission without claiming binary inspection evidence.
The pinned MLIR verifier accepts both readable FMA source examples.

Run the focused checks:

```sh
make floating-execution-regression
python3 ci/check_assumptions.py
```
