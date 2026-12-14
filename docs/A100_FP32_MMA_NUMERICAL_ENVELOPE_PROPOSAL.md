# A100 FP32-accumulator MMA envelope

Status: approved target envelope.

This document specifies the reviewed target envelope for one instruction:

```text
mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32
```

A and B use FP16 storage. C and D use FP32 storage.
The proposed contract name is `a100-mma-f32-f16-m16n8k16-envelope/v1`.
The approved [FP16 MMA envelope](A100_MMA_NUMERICAL_ENVELOPE.md) covers a different accumulator and output format.
The [shared model](../src/spec/target/MmaSingleNumerics.v) and [A100 instance](../src/spec/profiles/a100_v0/MmaSingleNumerics.v) implement the approved numerical premise.
The compiler has no registered pass that uses this instruction.

## Review decision

The user approved this conditional instruction envelope as an explicit A100 target-conformance premise.
Keep `fp16-rounded-dot/v1` as the AWQ default output policy.
A pass must supply a separate complete-output proof before it can use the instruction.
If the candidate budget exceeds that policy, retain exact fallback or return the policy change for review.
No broader output tolerance is proposed here.

The target contract does not change the deterministic semantics of scalar floating-point instructions.
Existing exact and numerical passes retain their current premises and guarantees.
The proposed MMA premise is required only by passes that use this instruction.

## Basis and limits

The pinned [PTX ISA 8.3 specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html#warp-level-matrix-instructions-mma) requires at least single-precision multiplication and accumulation for this form.
It leaves accumulation order, rounding, and subnormal handling unspecified.
It also requires matching warp participation and instruction qualifiers.

The complete error envelope below is an additional target modeling premise.
PTX precision statements alone do not prove its constants or event allowance.
The conditional Rocq laws prove consequences of that premise.
They supply no universal hardware-conformance proof.
Native instruction probes provide finite diagnostic evidence.
Complete kernel validation remains required during pass integration.

## Per-instruction relation

Each scalar D element combines sixteen products and one seed C.
Define exact values:

```text
ideal = C + sum(A[k] * B[k], k = 0..15)
T     = abs(C) + sum(abs(A[k] * B[k]), k = 0..15)
```

Use integer units of `2^-149`, the smallest FP32 subnormal.
Existing FP16 product integers use units of `2^-48`.
Multiplication by `2^101` converts those product integers exactly into the proposed units.
An FP16 output unit uses the scale factor `2^125` in these same units.

| Parameter | Proposed value | Purpose |
| --- | --- | --- |
| Inner dimension | 16 | Products for each output element |
| Relative denominator D | `2^23` | Permit the full single-precision spacing, including non-nearest rounding |
| Absolute noise H | `2^23` units | Value `2^-126`; allow loss of subnormal intermediate values |
| Rounding allowances | 18 | Conservative budget for one scalar instruction result |
| Maximum finite FP32 magnitude | `(2^24 - 1) * 2^104` | Finite output headroom |

The 18 allowances are modeling choices. They do not specify eighteen physical rounding events.
Calculate the integer budget:

```text
E(0)     = 0
E(j + 1) = E(j) + ceil((T + E(j)) / 2^23) + 2^23
error    = E(18)
```

For a supported tile, require the actual FP32 output to be finite and satisfy:

```text
abs(D_actual - ideal) <= E(18)
```

The bound permits approximately `2.146e-6 * T + 2.116e-37` in value units.
The relative term is about 0.000215 percent of T.
It measures the absolute magnitudes of the terms, including terms that cancel.
It does not give a relative error bound against a near-zero final result.
The integer recurrence governs acceptance; these decimal values are descriptive approximations.

| T in value units | E(18) in value units |
| --- | --- |
| 0 | `2.115892199674522e-37` |
| 1 | `2.145769386176216e-6` |
| 16 | `3.433231017881946e-5` |
| 256 | `5.493169628611114e-4` |

The calculator uses exact integers and retains decimal output separately.

## Guards and complete caller coverage

The instruction envelope applies when both operand lists contain sixteen elements.
Each A and B element must be an FP16 normal value or signed zero.
C must be an FP32 normal value or signed zero.
The norm plus its budget must fit the finite FP32 range.
Every participating warp must satisfy the execution and fragment-layout conditions.

| Case | Required pass behavior |
| --- | --- |
| Supported operands with finite headroom | The proposed MMA relation can apply |
| Subnormal intermediate arithmetic | Covered by the absolute noise allowance |
| Subnormal A, B, or C operand | Execute the complete original-output fallback |
| NaN or infinity operand | Execute the complete original-output fallback |
| Missing headroom or unsafe final FP16 conversion | Retain exact fallback unless another accepted proof applies |
| Failed tile guard after earlier partial tiles | Recompute the complete original output |
| Empty reduction | Preserve original source bits through the exact path |
| Inputs, inactive output, allocation metadata, and guards | Preserve the existing exact framing requirements |

The caller contract still accepts every initialized FP16 bit pattern.
A shared pass must implement the guard and exact fallback over that full domain.
A guard for one scalar output cannot justify divergent warp execution.
The pass must construct a uniform decision over the complete instruction tile.

## Shared conditional proof interface

The review module contains the proposed definitions and closed conditional laws.
It retains the original review definitions.
The production model has universal guard and checker equivalence proofs against these definitions.
The compiled source does not add an axiom or install a capability.

| Law | Established result |
| --- | --- |
| `proposal_check_spec` | The executable scalar checker agrees with the output relation |
| `proposal_conforming_checked` | Supplied target conformance makes a guarded native result pass the checker |
| `proposal_guard_headroom` | An accepted guard establishes a decoded tile and FP32 headroom |
| `proposal_error_nonnegative` | Every nonnegative norm has a nonnegative budget |
| `proposal_source_endpoint` | Source error and MMA error compose around the same exact ideal |
| `proposal_chained_error` | A tile retains error already present in its actual FP32 seed |
| `proposal_budget_composes` | Sequential error budgets compose exactly with an increased norm |
| `proposal_fp16_endpoint` | Source error, MMA error, and final conversion error give an FP16 output distance |
| `proposal_fallback_exact` | A failed guard requires the original result bits |

The target premise has this form:

```text
forall tile actual,
  supported_tile(tile) -> native_instruction(tile, actual) ->
  finite(actual) and abs(actual - exact_ideal(tile)) <= envelope(tile)
```

Eight compiled examples check a unit tile, nearby results, NaNs, subnormal operands and seeds, and missing finite headroom.
The review record retains the exact source hash, toolchain, and assumptions output.
These examples check the proposed model; they do not measure hardware.

## Complete-output obligations

An instruction relation is one premise of a compiler pass.
The pass must also prove source term correspondence, fragment ownership, participant coverage, initialized reads, completion, and exact memory framing.
The final FP16 conversion needs its own rounding bound and finite-range proof.
The complete candidate budget must fit the source-bound output policy.
The public compiler must bind these facts to its accepted source and replay receipts.

For example, a sequential chain over 4096 terms uses 256 sixteen-term tiles.
A conservative repeated recurrence uses 4608 allowances.
At T=32768, that recurrence gives about 18.004944 of FP32 accumulation error in value units.
This is a worst-case proposed bound, not a measured error or a complete FP16 output allowance.
The source endpoint and final FP16 conversion still contribute to the complete-output bound.
Parallel trees and split-K merges need their own schedule law.

## Performance context and next implementation

The [current follow-up study](../bench/problems/awq_gemv/optimizations/geometry_followup/REPORT.md) measures 36.812 us for the retained kernel and 12.288 us for matched Marlin.
The additional layout and native metadata recipes provide no speedup.
[Marlin's implementation notes](https://github.com/IST-DASLab/marlin) describe tensor-core execution, activation reuse, asynchronous weight loads, and buffered shared-memory transport.
Our next transformations must reduce repeated data movement and reduction overhead.

Ordered tiling and quantization metadata reuse remain shared compiler work under the existing arithmetic rules.
The reviewed FP32 MMA premise would permit the later tensor-core path to use a tighter accumulation envelope.
Approval of this proposal does not establish that path's correctness or performance.

## Production model checkpoint

The shared definitions are in `spec/target/MmaSingleNumerics.v`.
The instruction dimension, denominator, noise, and allowance count are parameters.
The A100 instance supplies the approved constants in `spec/profiles/a100_v0/MmaSingleNumerics.v`.
Other GPU profiles can supply separate parameter records and conformance premises for the same arithmetic formats.

`a100_single_matches_approved_guard` and `a100_single_matches_approved_checker` establish universal equivalence to the reviewed definitions.
The tests compare every possible input and result symbolically.
Fourteen finite examples cover shape, signed zero, NaNs, infinities, subnormal inputs, finite headroom, cancellation, and budget boundaries.
The source is `test/ir/MmaSingleNumericalRegression.v`.

The generic `accumulation_error_budget_chunks` law now resides in `spec/ir/AccumulationBudget.v`.
The existing FP16 MMA profile reuses that law without a statement or budget change.
`finite_outputs_three_errors_budget` composes source error, candidate error, and final storage conversion error.
The FP32 target law `mma_single_fp16_endpoint_budget` instantiates this shared result.
A pass must still establish each premise and containment in its selected complete-output policy.

The native probe executes one instruction per complete warp tile.
It checks 537 accepted tiles, including 512 random tiles, for 68,736 scalar outputs.
All checked outputs satisfy the approved envelope.
All 2,816 exact fragment-layout outputs agree with the independent integer reference.
Seven unsupported tiles are rejected before execution.
The largest observed error is about 16.4 percent of its allowed envelope.

The diagnostic source is `test/native/a100_mma_single_envelope.cu`.
The runner is `test/native/check_a100_mma_single_envelope.py`.
The compiled SASS contains `HMMA.16816.F32` instructions.
The probe runs on an A100 80 GB PCIe with pinned CUDA 12.3.107.
It supplies no full-kernel performance result.

The public pass catalogue and default numerical policy are unchanged.
Native MMA is not yet a registered compiler pass.
The [checkpoint record](validation/fp32_mma_model/README.md) retains the compiled laws, native evidence, and reproducible checks.
