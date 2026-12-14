# FP16 packet transport

Date: 2026-10-12.
The checked A100 target supports eight global FP16 lanes as a sixteen-byte packet.
The target extension has explicit user approval.
The public `memory.fp16.pack` pass accepts canonical adjacent scalar groups.
Shared byte proofs, typed scalar expansion, total serial admission, cumulative refinement, replay, and A100 comparisons support that consumer.
Shared [adjacent store scheduling](../src/forms/store_schedule/README.md) is available.
The shared [batch scheduler](../src/forms/batch_schedule/README.md) now collects all eight AWQ scale loads and output stores.
The public normalization consumers now form canonical groups, and the shared grouped mapper retains their packet nodes.
The mapped AWQ study records integration.

## Why the packet is needed

The [wide AWQ study](../bench/problems/awq_dequantize/wide/optimizations/baseline/REPORT.md) stores eight adjacent FP16 results for each packed input word.
Its selected compiler candidate takes 133.704 microseconds, compared with 30.520 microseconds for the pinned reference.
The candidate uses scalar half loads and stores.
The reference uses vector memory instructions.
These results give packet transport a measurable optimization goal.
A hardware-counter profile remains necessary to attribute the measured time difference.
The [measure-first workflow](EXPERIMENTAL_BENCHMARKING.md) permits explicitly unverified literal MLIR trials before a complete public pass.

## Shared byte model

[`PacketTransport.v`](../src/spec/machine/PacketTransport.v) separates lane count from element storage size.
A `memory_packet` contains a storage kind and a list of representation bits.
`packet_valid` requires every scalar storage value to be valid.
Encoding uses the existing typed storage codec for each lane, in memory order.

For example, this FP16 packet contains positive and negative signaling NaNs, signed zeros, subnormals, and large finite values.

```text
lane bits: 7c01 fc01 8000 0000 0001 8001 7bff fbff
little-endian bytes:
01 7c 01 fc 00 80 00 00 01 00 01 80 ff 7b ff fb
```

Transport keeps these representation bits for valid typed values.
The existing arithmetic policy continues to govern scalar calculations.
Each pair of half values forms one 32-bit carrier through the byte codec.
Eight half values therefore form four carriers and occupy sixteen bytes.
These proofs apply to valid NaN encodings, signed zero, subnormals, and ordinary values.
They introduce no numerical assumption.

The shared proofs establish these facts:

| Theorem | Result |
| --- | --- |
| `packet_encode_length` | Packet size equals lane count multiplied by scalar storage size. |
| `packet_store_byte_expansion` | Consecutive scalar lane writes have the exact concatenated byte effect. |
| `packet_store_frame` | Every byte outside the packet remains unchanged. |
| `packet_scalar_load_spec` | Successful scalar loads return valid typed lanes at their exact byte offsets. |
| `fp16_packet_carriers_total` | Every even number of half lanes can form 32-bit carriers. |
| `fp16_packet_carriers_exact` | Carrier count, type, validity, and encoded bytes match the half packet. |
| `fp16_packet_carrier_store_exact` | Carrier writes and half-lane writes have the same final byte effect. |
| `packet_element_order_reference` | Checked independent lane permutations preserve reference memory. |

[`PacketLoad.v`](../src/spec/machine/PacketLoad.v) connects carrier encoding to actual checked memory loads.
`packet_typed_load_encoding` identifies the exact bytes returned by a successful typed load.
`fp16_pair_load_bytes` combines two adjacent half reads from the same memory.
`fp16_pair_actual_load_carrier` proves correspondence when both half reads and the 32-bit carrier read succeed.
This last theorem retains the actual access-success premises.
The pass must establish those premises from bounds, alignment, ownership, and initialized memory.

Native carrier writes and reordered scalar writes still need ownership and conflict checks.
Source refinement also requires the pass's completion and memory-order proofs.

## Bounds and actual alignment

[`PacketGuard.v`](../src/spec/ir/PacketGuard.v) proves the common packet guard arithmetic.
The guard uses the actual canonical view address, element index, element size, packet width, and view extent.
For eight FP16 lanes, the wide branch needs:

```text
0 <= index
8 <= extent
index <= extent - 8
(view_address + 2 * index) mod 16 = 0
```

The address calculation can wrap in a 64-bit index container.
`packet_wrapped_alignment_exact` proves that a fitting power-of-two mask keeps the actual address residue.
`packet_guard_indices_safe` proves lane bounds under its extent and index-width premises.
`packet_extent_subtraction_safe` supplies the signed subtraction condition.

The AWQ caller contract guarantees two-byte alignment.
For example, address `4098` meets that condition but fails the packet alignment check at index zero.
At index seven, its packet address is `4112`, which meets the sixteen-byte alignment condition.
The emitter checks each actual access address.
It uses the wide branch when the guard succeeds and the original scalar accesses otherwise.

The pass must identify complete source groups and preserve scalar tails.
Source admission must establish completion of all original scalar accesses.
The guard cannot make an incomplete source group valid.

## Checked target capability

The [A100 instance](../src/spec/profiles/a100_v0/Vector.v) contains this shape:

```coq
{| transport_width := 8;
   transport_kind := FloatingStorage Binary16;
   transport_space := GlobalSpace |}
```

The existing two four-lane shapes remain supported.
The common capability keeps these fields:

```text
required alignment: 16 bytes
storage layout: contiguous scalar lanes
element order: unspecified
atomicity guarantee: existing scalar element guarantees
```

The [target checker](../src/spec/target/Vector.v) accepts four I32/FP32 lanes or eight FP16 lanes in global memory.
`vector_transport_fragment_size` proves that every admitted shape occupies sixteen bytes.
`checked_target_vector_transport` returns the explicit supported fragment and capability membership.
Existing four-lane normalized nodes and public passes retain their shape checks.

NVIDIA's PTX model permits unspecified element ordering for vector and packed memory operations.
These accesses require natural alignment for their total size.
See the [memory model](https://docs.nvidia.com/cuda/archive/12.3.0/parallel-thread-execution/index.html#memory-operations-on-vector-data-types) and [alignment rules](https://docs.nvidia.com/cuda/archive/12.3.0/parallel-thread-execution/index.html#alignment).
The target capability supplies scalar element guarantees without a sixteen-byte atomicity guarantee.
Hardware conformance and downstream compiler refinement remain the existing external acceptance obligations.

## Typed expansion and native emitter

[`NormalizedPacket.v`](../src/spec/ir/NormalizedPacket.v) accepts eight FP16 lanes on static rank-one identity global views.
Its scalar expansion has fourteen index operations and eight scalar memory operations.
Successful decoding establishes typed primitive correspondence through the existing decoder.
The tests reject duplicate load results, identifier collisions, unsupported layouts, and unsupported types.

[`NormalizedPrinter.v`](../src/emit/NormalizedPrinter.v) selects the checked capability and requires 64-bit native pointers.
[`NormalizedPacketPrinter.v`](../src/emit/NormalizedPacketPrinter.v) retains the previous qualified names through compatibility definitions.
It emits a separate address guard for each load or store packet.
The load branch returns `vector<4xi32>` through `scf.if`, then bitcasts and extracts the eight FP16 lane values.
The store branch bitcasts eight FP16 lane values to four 32-bit words.
Both fallback branches retain the eight scalar FP16 accesses.
The four-word carriers perform byte transport without floating-point arithmetic.

The first native prototype used `vector.load` with `vector<8xf16>`.
The pinned backend split that load into scalar half loads.
Explicit LLVM global carrier loads and stores retain the required native instruction width:

```mlir
%pointer = llvm.inttoptr %address : i64 to !llvm.ptr<1>
%packet = llvm.load %pointer {alignment = 16 : i64}
    : !llvm.ptr<1> -> vector<4xi32>
```

The fixture uses exact Rocq-generated MLIR.
The saved native evidence contains that text, PTX, SASS, source hashes, and commands.
PTX contains vector and scalar load/store branches.
SASS contains `LDG.E.128` and `STG.E.128`.
The copy fixture uses twenty registers and zero stack, local, or shared bytes.

That first prototype record has `public_candidate: false` and retains its historical source hashes.
The current packet node is part of the normalized body AST.
The public consumer uses the common source-step certificate and registry.
The separate public evidence covers exact artifacts built from fresh public replay.

## Public canonical packing

The [pass guide](../src/forms/fp16_packet/README.md) specifies the accepted 22-primitive source group.
Seven constants and seven additions precede eight adjacent loads or stores.
Each addition has the parsed empty overflow flags.
The first access uses the common base index directly.
The remaining accesses use the seven addition results.

For the copy fixture, apply these requests:

```python
compiler.apply(compiler.propose("memory.fp16.pack", [0], integers=[8]))
compiler.apply(compiler.propose("memory.fp16.pack", [22], integers=[8]))
```

Packing retains decoded scalar instruction positions.
The packet node decodes to the same index and memory computation.
The common certifier carries the checked caller witness through exact signature equality.
It checks total candidate execution admission under the same caller contract.
It checks parameter equality and proved decoded region equivalence.
Each accepted step therefore carries source refinement and complete serial execution for every permitted caller.
The public stage then composes that refinement with the immutable source.

This consumer also handles nested serial sites, prior operand commutation, and ordinary input/output aliases.
Every source load remains before the copy or reversal stores.
The independent lane addresses within each packet remain distinct.
The [scalar-expansion theorem](../src/spec/ir/NormalizedPacketExpansion.v) preserves successful decoding throughout structured bodies.
Printer checks establish unique packet temporary names and separate scalar, packet, and existing vector namespaces.

The pass retains source instruction order and generates no additional scalar work.
The current certifier accepts serial stages.
Checked scheduling and index normalization prepare the interleaved AWQ body for this consumer.
Packing precedes grouped GPU mapping in the [wide study](../bench/problems/awq_dequantize/wide/optimizations/packets/REPORT.md).

## Shared scheduling laws

[`StoreScheduling.v`](../src/analyses/memory/StoreScheduling.v) proves completed store movement across memory-independent SSA computation.
Existing bindings preserve the store's view, value, and index operands.
The reverse schedule reaches the same final environment and exact memory.

[`MemoryInstructionScheduling.v`](../src/analyses/memory/MemoryInstructionScheduling.v) proves completed store movement across a load from another allocation.
Successful stores frame every other allocation.
Loads depend on the actual record of their read allocation.
A fresh load binding preserves the existing store operands.
These facts establish the same final environment and memory after movement.

For example, this movement needs distinct input and output allocation identities:

```text
source:    store(output[i], value); x = load(input[j])
candidate: x = load(input[j]); store(output[i], value)
```

The local theorems retain successful execution, actual descriptor, and separation premises.
The registered [store-scheduling consumer](../src/forms/store_schedule/README.md) derives parameter-view separation from contract clauses.
Shared rules compose exact local movement through complete sequences and typed loops.
The consumer checks total candidate admission and constructs cumulative source refinement.
Shared load and SSA scheduling now collect adjacent scale loads.
The shared batch pass collects complete eight-lane groups.
The zero-index pass prepares lane zero.
Shared [scalar replay and budget proofs](INDEX_NORMALIZATION.md) now establish exact fresh definitions and memory indices, including poison and wrapping.
The public [lane-rematerialization consumer](../src/forms/index_lanes/README.md) now prepares canonical prefixes for the serial packet pass.
The shared grouped mapper now accepts valid packet nodes and retains them through its independent admission and refinement checks.

## Original packet consumer validation

This section records the first public packet consumer checkpoint.
The complete proof build passes.
The strict audit verifies 4,148 closed entries with zero axioms.
All 72 reviewed numerical dependency sets remain unchanged.
The 109 public compiler tests and 113 local tests pass.
The packet foundation and AST/emitter regressions contain 59 formal cases in total.

The public A100 runner compares copy and lane reversal.
It covers all 64 pairs of even input/output residues modulo sixteen at six element indices.
Additional alias cases use the same allocation for input and output.
Every case compares complete allocations, inactive bytes, an unrelated allocation, and external guards.
The payload includes signaling and quiet NaNs, signed zeros, subnormals, infinities, and finite values.
Fresh replay, exact binary hashes, loaded resources, and launch bindings precede native execution.
These finite comparisons retain external compiler and hardware correspondence premises.

Run the example with the pinned tools:

```sh
make source-public-regression
make packet-transport-regression
```

Use the [native instructions](../src/forms/fp16_packet/README.md#reproduce) for complete guarded A100 comparisons.
The earlier prototype remains a separate historical record.

## Mapped packet validation

The mapped small AWQ study preserves packets through complete grouped launches.
All 20 A100 comparisons pass for the original FP16 and FP32 sources.
The launch has two blocks with 128 threads each.
FP16 emits guarded 128-bit loads and stores and uses 31 registers; FP32 uses 32 registers.
Both artifacts have zero stack, local, and shared bytes.
Eight new formal cases, all 140 public API tests, and 113 local tests pass.
The strict audit verifies 4,360 closed entries with zero axioms.
All 72 numerical dependency sets remain unchanged.
Timing is unmeasured for this small source.

## Remaining AWQ integration

The shared batch consumer collects all eight scale loads and output stores.
The [normalization foundations](INDEX_NORMALIZATION.md) establish fresh SSA framing and checked affine index equality.
The next steps are:

1. Reuse checked caller evidence during serial re-intake.
2. Repeat the wide study with the original source, contract, input data, and timing method.
3. Select further shared transformations from those measurements.
