# A100 execution model with examples

The machine model supplies the rules used to decide whether a transformation is legal on the selected target.
Portable contracts describe those rules.
The A100 profile supplies the implemented capability instance and encoded architecture data.

This chapter connects coordinates, memory, scheduling, synchronization, and numerical behavior to concrete programs.
Read [minimum scope](MINIMUM_A100_MODEL.md) for the boundary between model capabilities and public compiler intake.

## Launch coordinates

A launch shape records three-dimensional grid and block sizes.
A thread context records its block and thread coordinates.
The target launch checker validates positive dimensions, per-dimension limits, and block volume.

For `grid = [2, 1, 1]` and `block = [8, 1, 1]`, there are sixteen participants.
`gpu.block_id x` has values zero or one.
`gpu.thread_id x` has values zero through seven.
The mapping `owner = 8*block_id.x + thread_id.x` produces owners zero through fifteen.

[LaunchContext.v](../src/spec/machine/LaunchContext.v) supplies physical coordinate semantics.
[A100 Launch.v](../src/spec/profiles/a100_v0/Launch.v) supplies the target instance.
[Complete-launch admission](COMPLETE_LAUNCH_ADMISSION.md) explains the shared symbolic participant constructor.

The profile records a warp size of 32 and a block-volume limit of 1,024 threads.
It also records per-dimension and resource constants in [Limits.v](../src/spec/profiles/a100_v0/Limits.v).
A pass can use a smaller launch when it satisfies the same checked laws.
Legality alone gives no performance ranking among valid launches.

## Scalar semantics

Integer values use bitvectors with explicit widths and operation properties.
The target index width is 64 bits.
Overflow flags and other retained attributes affect definedness and transformation premises.
The source decoder and scalar checker bind those properties to actual instructions.

For unflagged `i32` addition:

```text
0xffffffff + 1 = 0x00000000
```

For address-index arithmetic, admission additionally needs representability and valid derived bounds.
A wrapped address computation can reach an unintended element even when its bitvector arithmetic is defined.
The bounded-index rules establish the stronger facts used by source memory checks.

## Byte memory and typed views

The memory model tracks allocation identity, domain, liveness, base addresses, sizes, permissions, and byte cells.
The A100 instance selects little-endian storage and 64-bit pointer bounds.
Global memory is caller-visible.
Shared and private domains carry block or thread ownership.

For a zero-offset `memref<4xi32>` at base 4096:

| Element | Byte interval |
| --- | --- |
| 0 | `[4096, 4100)` |
| 1 | `[4100, 4104)` |
| 2 | `[4104, 4108)` |
| 3 | `[4108, 4112)` |

A typed load checks the descriptor, bounds, alignment, permissions, domain access, and initialized bytes.
A store checks the corresponding writable access and encodes its exact scalar bytes.
Load/store inverse laws connect typed values to the same byte representation.

[Byte memory](BYTE_MEMORY_MODEL.md), [typed memory](TYPED_MEMORY_MODEL.md), and [memory layout](MEMORY_LAYOUT_MODEL.md) explain these laws.
The selected initial model uses one canonical virtual mapping per allocation.
Ordinary aliases can still share that allocation identity.
Alternative virtual mappings of the same bytes require further proxy capability semantics.

## Memory independence

Suppose iteration `i` reads input interval `[4*i, 4*i+4)` and writes the corresponding output interval.
Two distinct iteration indices have disjoint output intervals.
A checked contract can place input and output in distinct allocations.
Validated allocation separation makes their actual byte ranges disjoint.

The shared access-event theorem establishes nonconflict for accesses within those separated allocations.
The iteration analysis connects the theorem to actual source instructions and descriptors.
The parallel pass then uses this evidence to reorder complete source iterations.

A read/write dependency across iterations requires preserved order or another proved transformation strategy.
For example, `output[i] += input[j]` inside a serial inner loop uses the preceding accumulator value.
Serial admission establishes valid execution of that dependency.
A parallel reduction requires a separate preservation proof.

## Scheduling and completion

The model represents per-thread control and collective execution transitions.
Threads can advance in different permitted interleavings.
Saved structured continuations retain nested control and loop state.
Owned memory and independence premises control which steps commute.

For an independent mapped elementwise loop, each source index belongs to exactly one owner.
A finite control rank establishes progress toward return.
Shared operational laws connect canonical phase execution with permitted maximal execution behavior.
The source-family certificate establishes completion and observation agreement under its stated premises.

[Interleaving](INTERLEAVING_MODEL.md), [operational confluence](OPERATIONAL_CONFLUENCE_MODEL.md), and [progress](PROGRESS_MODEL.md) give detailed interfaces.
Complete participants come from symbolic launch dimensions and coordinate lookup.
The shared constructor derives participant validity from dimensions and coordinate lookup.

## Barriers and visibility

A full-block barrier coordinates a dynamic occurrence among all participating threads in that block.
A wait state stores the barrier occurrence and continuation.
The block releases the barrier after the required arrivals.
Publication records support later memory visibility reasoning.

Consider this shared-memory pattern:

```text
thread t stores shared[t]
all block threads reach the same barrier occurrence
thread t loads shared[next(t)]
```

Its validity requires owned shared storage, initialized writes, uniform arrival, matching dynamic occurrences, and progress.
The visibility relation must connect the observed read to an allowed preceding write.
Moving the barrier or moving the read across it requires proofs for those conditions.

[Barrier model](BARRIER_MODEL.md), [ordering](ORDERING_MODEL.md), and [visibility](VISIBILITY_MODEL.md) explain the contracts.
These capabilities exist in the machine model.
Current public source intake has no barrier or scratch fragment, so the example describes a model capability and future compiler use.

## Vector transport

A grouped transfer of four 32-bit lanes accesses sixteen contiguous bytes.
The A100 vector contract supplies its alignment and representation laws.
The compiler's vector pass checks actual sixteen-byte alignment separately for each view.
A scalar fallback handles other addresses admitted by the original four-byte contract.

The transport law preserves the bytes associated with each scalar lane.
It permits independent lane access order and provides no stronger atomicity guarantee.
Iteration independence supplies the required nonconflict evidence around those accesses.
The full-group loop and scalar tail together cover the original source count.

Read [Vector.v](../src/spec/target/Vector.v), [A100 Vector.v](../src/spec/profiles/a100_v0/Vector.v), and [vector transport](VECTOR_TRANSPORT_MODEL.md).
The registered pass guide explains the exact generated structure.

## Floating-point behavior

FP16 and FP32 values retain representation bits through storage.
Their arithmetic semantics include rounding modes, signed zeros, infinities, subnormals, NaNs, and supported conversions.
The target numerical contract states permitted instruction outcomes.
Arithmetic NaN results can have documented encoding alternatives.

The public compiler currently admits a narrower FP32 fragment with nearest-even addition and multiplication.
Its modeled passes preserve deterministic reference results.
Its supported native comparator permits alternative arithmetic NaN encodings in declared active output cells.
Universal source-derived numerical coupling remains an extension.

The [FP32 tutorial](FP32_POINTWISE_GUIDE.md) and [floating architecture](FLOATING_POINT_ARCHITECTURE.md) explain these layers.

## Resource legality

The resource checker combines declared storage, inspected binary usage, launch dimensions, and loaded function limits.
It checks registers, shared bytes, local bytes, stack policy, and maximum block threads.
The selected baseline requires zero dynamic shared-memory bytes.

For a proposed block size, the builder computes the bound register allocation and requests target acceptance.
A valid source-stage transformation can still produce a binary rejected by a resource check.
That candidate requires another checked launch choice or code-generation strategy.
Resource validity leaves occupancy and latency as measured performance questions.

[Resources.v](../src/spec/target/Resources.v) defines the portable checker.
[A100 Resources.v](../src/spec/profiles/a100_v0/Resources.v) supplies profile data and binding.
The [resource model](RESOURCE_MODEL.md) explains declared, inspected, and loaded limits.

## Extend to another GPU

Keep source semantics and generic transformation interfaces parameterized by required capabilities.
Supply the next profile's launch, memory, synchronization, numerical, transport, and resource laws.
Add its backend recipe, ABI transport, binary inspection, and native evidence.

A pass can apply on every profile that supplies its premises.
A profile lacking a required capability can reject that pass or use another implementation.
The [roadmap](TARGET_PROFILES.md) gives the second-target completion criteria.

External compiler and device conformance remain premises of native acceptance.
The [refinement guide](SOURCE_REFINEMENT_MODEL.md#external-correspondence) lists the full boundary.
