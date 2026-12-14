# Canonical FP16 or BF16 scalar packing

The public pass `memory.fp16.pack/v1` replaces one canonical scalar group with a checked packet node.
It accepts serial checked stages, including sites inside bounded serial loops.
The packet has eight lanes on a static rank-one identity global FP16 or BF16 view.

## Source group and request

The group contains 22 consecutive primitives:

1. Seven index constants, with values one through seven.
2. Seven index additions, each adding its constant to the same base index.
3. Eight loads or eight stores of the same format, in increasing address order.

The first access uses the base index directly.
The remaining accesses use the seven addition results.
The index operations have consecutive fresh result identifiers.
Parsed additions have explicit empty overflow flags.

Use integer parameters `[8]`, an instruction path, and an empty string list.
For the copy fixture, the load group starts at `[0]` and the store group starts at `[22]`.
Packing retains these decoded instruction positions.
The pass counts existing packet and vector nodes by their scalar expansion lengths.
A path inside an existing packet is rejected.

```python
compiler.apply(compiler.propose("memory.fp16.pack", [0], integers=[8]))
compiler.apply(compiler.propose("memory.fp16.pack", [22], integers=[8]))
emission, receipt = compiler.artifact()
```

The public tests provide copy, lane reversal, aliases, nested sites, and prior operand exchange.
The A100 runner builds exact public artifacts.

## Proof and checking

[Rewrite.v](Rewrite.v) constructs a proposed normalized AST.
[Extension.v](Extension.v) calls the shared [source-step certifier](../../framework/SourceStepCheck.v).
Recognition alone supplies no refinement certificate.
The certifier repeats total admission with the same caller contract and checks decoded parameter equality.
It then checks decoded region equivalence with shared instruction laws.
The accepted source step therefore carries universal serial completion and cumulative source refinement.

The [scalar-expansion theorem](../../spec/ir/NormalizedPacketExpansion.v) preserves successful decoding through complete structured bodies.
[NormalizedPacket.v](../../spec/ir/NormalizedPacket.v) defines the typed packet and its exact 22-primitive expansion.
[NormalizedPrinter.v](../../emit/NormalizedPrinter.v) uses the checked target capability to emit guarded native transport.
The existing byte, carrier, and guard proofs are documented in [FP16 packet transport](../../../docs/FP16_PACKET_TRANSPORT.md).
External printer, backend, ABI, and device correspondence premises remain in native acceptance.

The packet checks its actual address for sixteen-byte alignment.
If that guard fails, it executes the original eight scalar accesses.
The caller contract can retain two-byte alignment.
Exact representation bits include NaN payloads, signed zeros, and subnormals.

## Current limits

This consumer retains instruction order and generates no additional scalar work.
The source-step certifier accepts serial stages.
Already launched stages require a separate proved consumer.
The pass rejects incomplete groups, changed index computations, changed memory operands, and unsupported target shapes.
A stale proposal or mutated replay record also fails the public checks.

AWQ interleaves lane computations, scale loads, and output stores.
Its current source needs checked scheduling and index normalization before canonical packing can apply.
[Issue #6](https://github.com/ut-infraai/kcert/issues/6) tracks that remaining integration and performance validation.

## Reproduce

Run these commands with the pinned tools:

```sh
make source-public-regression
make packet-transport-regression
PYTHONPATH=. python3 study/compiler_requests/awq-dequantization/fp16-canonical-packing/reproduce.py
CUDA_VISIBLE_DEVICES=1 python3 study/compiler_requests/awq-dequantization/fp16-canonical-packing/native_checks.py \
  --output outputs/fp16-canonical-public/new-run \
  --device YOUR_SELECTED_CUDA_UUID
```

Select a new native output directory for each run.
Use the physical CUDA UUID for the selected device.
The model-only reproduction uses a symbolic device label.
