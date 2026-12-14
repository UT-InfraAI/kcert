# AWQ matrix-vector multiplication

The wide-output experiment measures 17.896 us with FP16 carries
and 18.888 us with FP32 carries at K=N=4096.
Its matched verified baseline measures 24.712 us and pinned Marlin measures 12.360 us.
The FP32 candidate matches the verified-control bits on both timing fixtures.
Both wide candidates remain experimental and unverified.
The registered pipeline still produces the scalar baseline.

Use the FP32 wide-layout request
to guide shared proof work for grouping, fusion, layout, and packed arithmetic.
The report includes the precision comparison, output-lane mapping, native resources, latency graphs, and finite-check scope.

The earlier MMA study, packed scalar arithmetic,
wide scalar tiles, and scalar fusion
retain negative search results.
The balanced-join study supplies a registered tree join,
but its matched timing retains the faster ordered join.
The unroll study records the verified 24.7 us baseline and hint ablation.

The initial full FP16 source admits through the shared conversion and bounded-shift rules.
The existing output-fold mapping pass accepts all 16 output columns.
The source-derived native policy covers ordered FP32 arithmetic and final FP16 truncation.
All 24 modeled cases and 42 A100 comparisons pass.
The mapped full `256 x 16` source measures 10.428 microseconds, versus 139.088 microseconds for the serial candidate.
The [full optimization report](../../../docs/AWQ_GEMV_REPORT.md) follows the study through the verified K=N=4096 paired-decode pipeline. Its final matched run takes 18.464 us, compared with 12.240 us for Marlin. It covers admission, numerical contracts, pass proofs, search, validation coverage, and host costs. The measurements below describe the original small baseline.
The fresh matched reference measures mapped GEMV at 10.280 us and current vLLM AWQ compute at 4.472 us.
The reference has a different accumulation policy, with concrete numerical differences recorded.
The [intake record](intake-checks.json) identifies the tested compiler build and its current limits.
Track the study in [issue #34](https://github.com/ut-infraai/kcert/issues/34).
The exact FMA checkpoint measures 10.112 us with 42 complete native checks and unchanged numerical results.

The later coalescing study uses
K=N=4096 and the registered exact `gpu.coalesce_workgroups` pass. It measures
36.644 us versus 145.664 us for the fresh 128-worker control. On the exact fixture,
the selected compiler kernel measures 36.560 us and the full pinned vLLM split-K 8
wrapper measures 36.864 us. The study includes latency graphs and complete
registration, replay, native-validation, and numerical-policy evidence.

The exact arithmetic integration study adds shared
execution and phase transport for changed pure instructions inside the generated GPU stage.
It uses the default FP16 output policy and retains the current launch and caller contract.
The [shared guide](../../../docs/OWNED_EXACT_REWRITES.md) gives pass examples and the remaining proof work.

The owned-stage load scheduling study adds shared pure/load execution and admission transport.
It tests two, 22, and 44 checked load moves and retains the control after matched comparisons.
The report includes latency graphs, native-code comparisons, validation, and construction costs.

## What the source computes

GEMV means matrix-vector multiplication.
An activation vector supplies one input value for each matrix row.
Each output column contains the sum of activation values multiplied by that column's dequantized weights.
This source combines weight decoding and multiplication in one computation.
It reads the packed weights directly.

The first matrix has 256 rows and 16 output columns.
Each quantization group contains 128 rows.
Weights and zero points use the [existing AWQ packing layout](../awq_dequantize/format.json).
Scales, activations, and outputs use FP16 storage.
The accumulator uses FP32.

For output column `c` and active row `k`, the source performs these operations:

```text
group = k // 128
q = decode_weight(k, c)
z = decode_zero_point(group, c)
w16 = round_f16(convert_i32(q - z) * scale[group, c])
term32 = round_f32(extend_f16(activation[k]) * extend_f16(w16))
acc32 = round_f32(acc32 + term32)
```

The accumulator starts at positive zero.
Rows contribute in increasing order from zero through `rows - 1`.
After the fold, the source rounds the accumulator to FP16 and stores the output.
For example, weight 5, zero point 3, scale 0.25, and activation 2 contribute 1 to the sum.

Multiplication and addition are separate operations.
The source has empty fast-math flags.
The numerical policy retains this operation order and each rounding step.
For FP32 terms `2^24`, `1`, and `-2^24`, the ordered sum is zero.
A different summation order can produce one.
Reduction reassociation needs a separately reviewed numerical relation.
The shared widened-half FMA pass proves that this source pattern permits exact FMA substitution.

The [format record](format.json) specifies storage sizes, nibble order, and rounding stages.
Its vLLM reference establishes the packing layout.
It supplies no claim of numerical equivalence with an optimized GEMV implementation.

## Source and caller contract

The [source MLIR](source.mlir) defines the primary behavior.
The [contract](contract.json) permits zero through 256 active rows and zero through one active vector.
The [witness](witness.json) supplies one valid caller.
The full contract includes empty and complete computations.

| Argument | View | Caller requirement |
| --- | --- | --- |
| `qweight` | `512xi32` | Four-byte alignment; readable and initialized |
| `qzeros` | `4xi32` | Four-byte alignment; readable and initialized |
| `scales` | `32xf16` | Two-byte alignment; readable and initialized |
| `activations` | `256xf16` | Two-byte alignment; readable and initialized |
| `output` | `16xf16` | Two-byte alignment; writable; separate from each input |
| `rows` | `index` | Value from zero through 256 |
| `vectors` | `index` | Value zero or one |

The input allocations can alias when their individual view conditions hold.
The contract has no finite-value restriction.
It requires initialization of each complete input view.
When `vectors` is zero, output bytes remain unchanged.
When `vectors` is one and `rows` is zero, each output contains positive zero.

The fixture adds 16 guard bytes to each allocation.
Complete observation checks include inputs, active outputs, inactive outputs, and these guards.
The fixture oracle uses the generated identity-layout callers.
Its exact rational arithmetic rounds each finite result separately.
Its arithmetic NaN encoding is a reference choice.
Native validation uses the existing permitted arithmetic NaN relation.

## Shared compiler support

All seven probe and source programs verify with pinned MLIR 22.1.8 and pass total admission.
The [mixed-precision guide](../../../docs/MIXED_PRECISION_FOLDS.md) gives source examples, facts, proofs, and conservative refusal conditions.

| Source feature | Shared capability |
| --- | --- |
| FP16 extension and FP16 truncation | `floating.format-conversion/v1` |
| Fitting unsigned index cast | `integer.index-cast-range/v1` |
| Source-bounded integer shift | `integer.bounded-shift/v1` |
| Quotient and remainder in mapped loops | Shared serial and mapped index dispatcher |
| Ordered FP32 arithmetic fold and final FP16 result | Source-bound complete output observation |
| Independent output mapping | Existing `loop.map_output_folds/v1` |

The mapper assigns independent output columns to GPU threads.
Each thread retains the source row order, FP16 weight rounding, separate FP32 multiplication and addition, and final FP16 rounding.
The caller domain stays unchanged.
The kernel package contains source, contracts, an independent oracle, validation runners, and results.
The production proofs reside in shared compiler modules.

The one-column FP32 control remains a separate numerical control.
It uses FP32 scales, activations, and outputs.
The primary source uses FP16 storage and weight dequantization.

## Reproduce the checkpoint

Run the independent reference tests from the repository root:

```sh
python3 -B test/local/test_awq_gemv_reference.py
```

The ten tests cover every finite FP16 representation, conversion boundaries, lane order, complete finite GEMV results, empty domains, and allocation framing.
They also demonstrate the effects of sum order and separate multiplication rounding.

On the pinned compiler host, run these commands:

```sh
python3 -B bench/problems/awq_gemv/preflight.py --require-full-admission
python3 -B bench/problems/awq_gemv/run.py --stage model
CUDA_VISIBLE_DEVICES=0 python3 -B bench/problems/awq_gemv/run.py --stage native
CUDA_VISIBLE_DEVICES=0 python3 -B bench/problems/awq_gemv/run.py --stage benchmark
```

The first command checks seven actual source programs and requires full FP16 admission.
The model command checks all 16 outputs at empty, partial, group-boundary, and full row counts.
It checks complete allocations, invalid callers, emitted MLIR, and fresh replay for serial and mapped candidates.
The native command builds exact compiler emissions and validates their inspected receipts on A100.
It compares complete allocations with the independent separately rounded oracle.
The benchmark command measures the complete `256 x 16` source with resident allocations.
Its CUDA event interval covers a graph of 128 repeated launches and reports the per-launch interval.
Its host measurement includes one driver launch through synchronization.
Builds, allocations, transfers, and correctness checks occur outside both intervals.
Generated records appear under `outputs/awq-gemv-intake/` and `outputs/awq-gemv-full/`.

## Next checkpoints

1. Use the shared owned-stage memory scheduling and checked native caller facts.
   The follow-up study records layouts, metadata recipes, and native inspection.
   Contextual half-product FMA now derives its premises from source definitions.
2. Use the registered ordered tiling pass, then add quantization metadata reuse.
   The tiling study measures a 29% latency reduction.
3. Add independent accumulators and reduction trees with complete FP32 error bounds.
4. Integrate fragment transport and complete-output containment under the approved FP32-accumulator MMA envelope.
5. Add asynchronous copy and safe pipeline reuse.

The development plan gives this order and its validation procedure.

Further opportunities include adjacent-column transport and reuse of activations, packed words, zero points, and scales.
Each accepted pass must preserve its stated source relation and the original caller domain.

## Numerical profiles

The [AWQ GEMV numerical contract](../../../docs/AWQ_GEMV_NUMERICAL_CONTRACT.md) defines the user-selected FP16 accumulation default.
Its API example binds this policy to source replay and native receipts. Exact registered passes retain zero added error.
The registered `parallel-half-dot-fp16` pass has complete modeled execution and output refinement.
Exact workgroup coalescing, loop hints, integer operand rewrites, and contextual half-product FMA compose with its numerical history.
The FP32-accumulator MMA target envelope is approved and modeled. Native MMA pass registration and complete-output containment remain further work.
The native numerical record contains ten fresh upstream comparisons.
The original source and caller contract remain the reference.

The paired FP16 FMA experiment measures literal partial-accumulator and worker-count choices under the default numerical policy.
The 32-worker prototype gives a small finite gain; the 64-worker version is slower.
Both remain explicitly unverified. The source package and production verified baseline retain their definitions.
