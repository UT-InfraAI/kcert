# Proposed A100 packed FP16 arithmetic contract

Status: approved by the user on 2026-10-18. The approved operations are
`add.rn.f16x2` and `mul.rn.f16x2`, with the per-lane result law below.
The production target definition is in `spec/target/PackedHalf.v`.
The A100 capability data is in `spec/profiles/a100_v0/PackedHalf.v`.
Compiler emission and pass integration are in progress.

Packed arithmetic needs a target contract for two FP16 operations in one 32-bit
register. The current scalar FP16 contract and packet-memory contract cover the
scalar operations and byte transport. The proposed contract states the result of
native packed arithmetic for each lane.

## Operations and results

| Item | Proposed rule |
| --- | --- |
| Operations | `add.rn.f16x2` and `mul.rn.f16x2`. |
| Representation | Bits 0 to 15 hold the low FP16 lane. Bits 16 to 31 hold the high lane. |
| Arithmetic | Each lane computes the corresponding scalar FP16 operation with nearest-even rounding. |
| Subnormals | Gradual underflow applies to operands and results. |
| Signed zeros and infinities | Each lane follows the existing scalar FP16 result relation. |
| Arithmetic NaNs | Each lane accepts the existing permitted arithmetic NaN class. |
| Transport | Packing, unpacking, loads, and stores keep their actual bits. |
| Accumulation | The selected AWQ recipe keeps its FP32 carry and existing FP16 output policy. |

NVIDIA documents independent half-word operations, nearest-even rounding, and
subnormal support for these instructions. Both instructions support `sm_53` and
later targets, which include A100. Half-precision arithmetic can return an
unspecified NaN. See the CUDA12.3 [addition specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#half-precision-floating-point-instructions-add)
and [multiplication specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#half-precision-floating-point-instructions-mul).
The emitter must use explicit `.rn` operations so the backend retains each
rounding point. Saturation, flushing, and fused arithmetic need their own rules.

## Formal premise

The [reviewed Rocq definition](../src/spec/target/PackedHalf.v) uses the
existing `half2_binary_outcome` relation in `analyses/vector/PackedHalfArithmetic.v`.
It adds a quantified conformance premise and proves the lane rule from it.
It declares no axiom. The A100 data enables the two reviewed arithmetic operations.
The compiler must check this capability before native packed emission.

```text
valid_packet(a) and valid_packet(b) and native(op, a, b, d)
  implies half2_binary_outcome(nearest_even, op, a, b, d)
```

For each result lane, the existing scalar result relation compares the actual
bits with the scalar reference. Non-NaN results must be exact. Arithmetic NaNs
use the approved NaN outcome relation. A pass must prove that its complete output
still meets the bound source policy.

## Effect on AWQ

The shared integer-nibble theorem already proves the biased FP16 subtraction
identity for all 256 nibble pairs. The packed reference laws combine two such
identities. After source fusion, packed scale arithmetic can compute the two
independent output lanes together.

The next compiler work must connect this arithmetic to a checked normalized
representation and its scalar expansion. It must prove the pass from that
expansion, then emit and validate the packed native instructions. The exact
fusion pass and its benchmark can proceed with the current target contract.

The [existing latency study](GENERATED_FUSION_BENCHMARK.md) records 18.84 us for
the manual packed FP32 reference and 21.72 us for generated row fusion with
tiling. These are earlier experimental timings. The registered pipeline needs
its own validation and timing records.
