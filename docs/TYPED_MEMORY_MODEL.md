# Typed integer and floating-point memory execution

Date: 2026-10-04.
This checkpoint connects typed scalar storage to the existing checked byte machine and ranked memref operations.
It supports integer storage widths and FP16 and FP32 raw representations.
It adds no arithmetic assumptions or new GPU capability.

## Shared execution

[TypedMemory.v](../src/spec/machine/TypedMemory.v) executes loads and stores through the existing byte evaluator.
Each operation uses the existing allocation, lifetime, address-domain, access-permission, bounds, alignment, and initialization checks.
Typed results retain their storage interpretation and exact raw bits.
Successful stores require valid bits and the declared interpretation.
An i32 value cannot enter an FP32 store through equal byte sizes.

The existing scalar integer representation supplies an internal bit container for byte execution.
The container performs no floating-point arithmetic.
The typed result separately records its integer or floating-point interpretation.
The compatibility theorem preserves existing integer stores for valid values.
The new layer does not change the existing integer evaluator or registry.

The byte proofs establish valid load results, safe accesses, and exact store effects.
A successful store changes only its declared byte interval in its selected allocation.
The store preserves other allocations and bytes outside that interval.
The universal store/load theorem retains every valid bit pattern for either byte order.
This includes signed zeros, infinities, and complete NaN signs and payloads.

## Ranked views

[TypedMemref.v](../src/spec/machine/TypedMemref.v) pairs a storage interpretation with an existing ranked descriptor.
Its checker requires the descriptor width to match the selected interpretation.
The operations reuse existing descriptor admission and index resolution.
This retains allocation identity, offsets, extents, strides, address spaces, and index definedness conditions.
Successful loads and stores derive the corresponding checked byte operation.

A typed cast retains the full descriptor and its interpretation.
It rejects an integer-to-floating-point cast with the same byte width.
A typed subview retains interpretation, allocation identity, and address space.
The existing subview rules determine its layout and bounds.
Aliased parent and subview descriptors continue to refer to the same bytes.

## Access events and visibility

[TypedAccess.v](../src/spec/machine/TypedAccess.v) adds typed values to actual shared byte-access events.
The base event retains its owner, allocation, domain, address, width, mode, and accessed bytes.
The typed event retains the selected interpretation and raw result bits.
The faithfulness proofs connect each event to the actual checked load or store.
Separate origin proofs retain the caller context, selected allocation, and resolved offset.

Removing instrumentation preserves every execution outcome.
This includes successful results and all rejection or fault outcomes.
A typed event's recorded bytes decode to its exact typed value.
The proof applies to both reads and writes.

The read reconstruction proofs reuse existing sequential, causal, and target visibility laws.
They reconstruct every visible byte before decoding the selected interpretation.
An event-validity premise refers to the memory at the access.
It does not require later scratch allocations to exist in initial caller memory.
A separate theorem retains the explicit physical visibility-conformance premise.
These proofs do not establish physical GPU visibility from a target name.

## Validation and remaining integration

The checkpoint adds 38 named results to the strict assumption audit.
All results require zero global axioms.
The numerical reference keeps its separate 50-entry foundation audit.
[TypedMemoryRegression.v](../test/ir/TypedMemoryRegression.v) contains 61 examples.

The examples cover these conditions:

- Special FP representations in both byte orders.
- Invalid bits and same-width integer-to-FP type mismatches.
- Misalignment, bounds faults, invalid indices, and missing allocations.
- Uninitialized or noncanonical bytes, dead allocations, and access permissions.
- Accesses from an incorrect block and rejected poison containers.
- Aliased subviews and actual typed load and store events.
- The checked storage roundtrip for every valid FP16 and FP32 bit pattern.

Run the focused regression:

```sh
make typed-memory-regression
python3 ci/check_assumptions.py
```

The [SSA transport model](FLOATING_SSA_MODEL.md) now adds floating-point bindings to the shared structured interpreter.
It connects exact bits to typed memory through runtime adapters.
Floating-point memref instruction dispatch, instruction schemas, normalized MLIR admission, and scheduling specialization remain open.
Per-GPU numerical contracts, comparisons, conversions, and numerical observation relations also remain open.
The [roadmap](COMPILER_REFERENCE.md) gives the baseline completion gate and optional accelerator extensions.
