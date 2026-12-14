# Floating-point NaN contract decision

Date: 2026-10-05. Option 1 is accepted.
The initial floating-point baseline remains incomplete.
Use permitted arithmetic NaN outcomes before target arithmetic admission.

## Current implementation

The reference uses one positive quiet NaN for arithmetic NaN results.
Its FP16 encoding is `0x7e00`.
Its FP32 encoding is `0x7fc00000`.
[FloatingArithmetic.v](../src/spec/numerics/FloatingArithmetic.v) supplies the reference arithmetic.
[FlocqBridge.v](../src/spec/numerics/FlocqBridge.v) supplies its NaN encoding proof.

Stored values retain their original sign and payload bits.
Typed loads, stores, and SSA transport preserve these bits.
The [SSA model](FLOATING_SSA_MODEL.md) records the implemented transport guarantees.

The current [native acceptance relation](../src/spec/acceptance/BaselineContracts.v) requires exact caller byte equivalence with modeled execution.
The retired legacy Release 1 numerical policy names (`spec/problem/Numerics.v`) did not implement an exception for NaN payloads.

## Target specification

The pinned CUDA 12.3.2 documentation specifies unspecified NaN results for single-precision and half-precision arithmetic.
See the [single-precision section](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#floating-point-instructions) and [half-precision section](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#half-precision-floating-point-instructions).
The model must not identify one reference NaN encoding as a hardware guarantee.

For example, FP32 addition of positive infinity and negative infinity produces NaN.
The reference returns `0x7fc00000`.
A different valid NaN encoding fails exact byte equality, although it can satisfy the documented arithmetic result contract.

## Options

| Option | Contract | Consequence |
| --- | --- | --- |
| 1. Permitted arithmetic outcomes | Permit the documented NaN results through an explicit result relation | Extend numerical observation, instruction refinement, and acceptance proofs |
| 2. Fixed backend NaN encoding | Require the backend recipe to produce the reference NaN encoding | Add explicit canonicalization and compiler preservation obligations |
| 3. Programs without arithmetic NaNs | Require proofs that arithmetic never produces NaN | Limit admission and defer general NaN result handling |

Option 1 is the selected contract.
It follows the documented instruction contract and permits other GPU profiles to supply different result relations.
The reference interpreter can retain its deterministic NaN choice.
One interpreter result does not cover all permitted target outcomes.

Option 1 must retain exact non-NaN results, including zero signs, under the selected rounding and subnormal modes.
It must also retain exact bit transport for loads, stores, casts, subviews, and SSA selection.
A load or store copies its actual operand bits.
It does not select a different NaN encoding.
An arithmetic result can have different permitted bits in separate executions.

The proof must identify the affected typed values and output locations.
Do not apply a general NaN exception to arbitrary memory bytes.
Retain exact non-output framing and allocation metadata.
Prove operation compatibility and result-relation composition before schedule and acceptance integration.
Any later operation that observes NaN payload bits needs its own legality conditions.

Option 2 can retain exact arithmetic result equality.
However, ordinary floating-point instructions alone do not establish that contract.
The backend must select the fixed encoding when its arithmetic result is NaN.
The compiler contract must account for this additional behavior.

Option 3 requires more than finite input values.
Finite computations can overflow to infinity.
Later operations can then produce NaN.
Admission must prove the required condition for intermediate results.

## Execution and foundation boundary

The shared executor must retain the existing strict assumption policy.
Keep mathematical reference correspondence proofs under the separate numerical foundation policy.
Use integer-only computation definitions in shared operation execution.
Prove their correspondence with the accepted Flocq reference separately.

A dependency probe ran with Rocq 9.1.1 and Flocq 4.2.2 on the authorized test host.
The following computation definitions have zero global axioms:

- `SpecFloat.SFadd`
- `SpecFloat.SFmul`
- `SpecFloat.SFcompare`
- `BinarySingleNaN.binary_round`
- `BinarySingleNaN.binary_round_aux`
- `BinarySingleNaN.Fplus_naive`

The later [pure computation checkpoint](FLOATING_COMPUTE_MODEL.md) implements addition, multiplication, and FMA with universal reference correspondence proofs.
It also implements the checked NaN result relation and its arithmetic compatibility proofs.
Instruction admission and target acceptance integration remain open.
The standard library addition and multiplication functions use nearest-even rounding.
Other supported modes require explicit adapters to the applicable Flocq computation definitions.

## Remaining integration

1. Connect typed floating-point memrefs and primitive instructions to the existing executor and access events.
2. Add checked comparisons, conversions, selection, and normalized MLIR schemas.
3. Integrate the selected result relation with A100 instruction contracts.
4. Prove scheduling and conditional acceptance with the selected result relation.
5. Run formal, extraction, integer build, and A100 regression checks.

The [roadmap](COMPILER_REFERENCE.md) retains the complete initial baseline gate.
BF16, packed quantization, warp operations, MMA, and asynchronous copies have separate capability gates.
