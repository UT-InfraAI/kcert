# AWQ kernel study

The next workload is groupwise INT4 dequantization, followed by a fused weight-only matrix operation.
This study extends the existing source compiler and A100 model through shared capabilities.
The [prepared package](../bench/problems/awq_dequantize/README.md) supplies concrete inputs and compiler probes.

## Background

AWQ selects quantized weights and scale factors from calibration data.
An inference kernel consumes those packed weights, scales, and zero points.
The [AWQ project](https://github.com/mit-han-lab/llm-awq) describes the calibration and inference workflow.
Our first compiler study begins with prepared quantized data.
Its correctness reference is the input MLIR operation on those data.
Accuracy against the original unquantized model needs a separate evaluation.

Packed storage is part of the workload definition.
The first case uses the output-column packing implemented by the pinned [vLLM dequantization source](https://github.com/vllm-project/vllm/blob/93d2cab35e8ae66bbaa1dea1c077986d5a79eb80/vllm/model_executor/layers/quantization/awq_triton.py).
Its eight logical columns select nibble positions `0, 4, 1, 5, 2, 6, 3, 7` from one 32-bit word.
Weights and zero points use the same order.
Zero points are direct unsigned values from zero through 15.
The [format record](../bench/problems/awq_dequantize/format.json) stores dimensions, storage formats, the upstream revision, and its source hash.
Other AWQ layouts can have their own source packages and conversion requests.

## First source

Use `K = 256`, `N = 8`, and group size `G = 128`.
The packed weight shape is `[256, 1]`; the packed zero-point shape is `[2, 1]`.
Scale and output shapes are `[2, 8]` and `[256, 8]`.
The serial MLIR accepts an active row count from zero through 256.
Eight column bodies make the packing order and shift amounts explicit.

For each row `k` and column `c`, the program computes:

```text
group = k // 128
shift = 4 * [0, 4, 1, 5, 2, 6, 3, 7][c]
q = (qweight[k] >> shift) & 15
z = (qzeros[group] >> shift) & 15
difference = signed_i32(q - z)
output[k,c] = round_format(convert(difference) * scales[group,c])
```

The integer difference is between minus 15 and 15.
Conversion to FP16 or FP32 is exact for these values.
Multiplication has one nearest-even rounding step in the selected format.
Fast-math flags are empty.
The primary source uses FP16 scales and output.
The FP32 variant provides a smaller integration step with the existing public storage format.

The source defines this operation order.
A later pass must preserve it or use an explicitly reviewed numerical relation.
Any numerical relation change needs a separate checkpoint.

## What the current compiler established

The actual [intake results](../bench/problems/awq_dequantize/intake-checks.json) identify the recorded compiler build and the exact source hashes.
All seven source probes verify with pinned MLIR 22.1.8.

| Probe | Public result | Meaning |
| --- | --- | --- |
| Integer masking | Admitted, executed, and replayed | Existing scalar bitwise admission is reusable |
| Grouped FP32 load using division by two | Admitted, executed, and replayed | Existing positive constant index quotient evidence is reusable |
| `arith.shrui` with a constant shift of four | Admitted, executed, and replayed | Shared constant facts and shift completion evidence are integrated |
| `arith.sitofp` from `i32` to FP32 | Admitted, executed, and replayed | Shared conversion totality is integrated |
| FP16 load/store | Admitted, executed, and replayed | Existing Binary16 storage is connected to public intake |
| Full FP32 dequantization | Admitted; six complete modeled and native row-count cases pass | Complete eight-lane observation metadata is implemented |
| Full FP16 dequantization | Admitted; six complete modeled and native row-count cases pass | Complete eight-lane observation metadata is implemented |

Each of the five admitted controls has three modeled caller checks and a fresh replay check.
Twelve finite reference cases cover empty input, each side of the group boundary, full capacity, inactive output, and input and allocation frames.
Those reference checks are preparation evidence.
All six [full FP32 modeled cases](../bench/problems/awq_dequantize/fp32/validation.json) pass with fresh replay.
They cover zero, one, 127, 128, 129, and 256 rows, input bytes, inactive output, and allocation guards.
All six [FP16 modeled cases](../bench/problems/awq_dequantize/validation.json) also pass.
The serial native record contains 12 finite cases and four arithmetic edge cases.

## Shared engineering checkpoints

### 1. Admit safe shifts

Implemented in [ScalarShiftAdmission.v](../src/analyses/admission/ScalarShiftAdmission.v) and registered as `integer.constant-shift/v1`.
Integer constants now retain source-derived bit evidence.
The emitter accepts the three supported shift instructions.
The [source tests](../test/compiler/test_shift_source_api.py) use nibble extraction, sign-bit extraction, and left shifts at four storage widths.
All 36 native comparisons pass on A100 GPU 1.
They cover three source bodies, four storage widths, and counts zero, one, and four.
The comparisons include input bytes, inactive output, and allocation guards.
Kernel latency remains unmeasured at this admission checkpoint.

Retain the existing poison semantics for oversized shifts.
Derive a shift bound from source constants or checked integer value facts.
A defined 32-bit operand and a shift from zero through 31 produce a defined shift result.
Connect this shared theorem to the composable admission registry.
Test each supported shift amount with top-bit-set words, and reject unproved or oversized amounts.
Reuse the rule for packed data decoding and integer flag extraction.

### 2. Admit integer-to-float conversion

Implemented in [IntegerToFloatAdmission.v](../src/analyses/admission/IntegerToFloatAdmission.v) as `integer.to-float/v1`.
The rule reuses the existing signed and unsigned conversion semantics and numerical proofs.
All 24 A100 comparisons pass for direct conversion and conversion after integer addition.
They cover signed and unsigned 32-bit and 64-bit inputs, empty and partial counts, rounding boundaries, tails, and guards.
The independent integer oracle handles values next to FP32 halfway points without host double rounding.
The full FP32 AWQ source now passes total admission and modeled reference validation.
The shared descriptor establishes complete eight-lane observation coverage and arithmetic-result provenance before applying the existing arithmetic NaN relation.

Use the existing signed and unsigned conversion semantics and numerical proofs.
Connect defined integer operands, declared width, rounding, result definedness, and floating facts to the common instruction certificate.
Keep numerical observation derivation, emission, replay, and native comparison consistent with the new operations.
Test signed negative inputs, unsigned high-bit inputs, and rounding boundaries in a second source.
Then admit and validate the full FP32 dequantization source.

### 3. Expose FP16 through the public workflow

The [FP16 public checkpoint](FP16_PUBLIC_GUIDE.md) is implemented.
Typed text conversion and public bindings now expose the existing Binary16 semantics.
Format-aware observation checks retain exact two-byte transport and support permitted arithmetic NaN outcomes.
All 24 A100 comparisons pass on transport, addition, multiplication, and signed integer conversion.
The existing parallel pass also passes on both pointwise arithmetic bodies.
The full FP16 AWQ source passes total admission, fresh replay, and all six modeled reference cases.
Reuse the existing FP16 byte storage and floating semantics.
Check exact transport separately from arithmetic comparisons.
Test signed zeros, subnormals, infinities, NaN storage, and the target's permitted arithmetic NaN results.
The shared [output-group checker](ARITHMETIC_OUTPUT_GROUPS.md) now supports complete native execution of both AWQ formats.
All 12 finite and four arithmetic edge cases pass on A100.
The [native record](../bench/problems/awq_dequantize/native-conformance.json) retains build, caller, receipt, and comparison identities.

These checkpoints belong in shared compiler modules.
The workload package supplies source, contracts, fixtures, and result checks.
The compiler request gives the minimal reproduction and completion criteria.

### 4. Optimize dequantization and add the matrix operation

The serial admission and native observation prerequisites are complete.
The shared [grouped mapping pass](GROUPED_OUTPUT_MAPPING.md) now maps packed words to GPU participants.
Each owner produces eight adjacent columns in the original operation order.
Extend mapping or vector passes from measured opportunities and prove them once for the supported source fragment.
Measure resident kernel event time separately from build, checking, and host launch time.

The [AWQ GEMV package](../bench/problems/awq_gemv/README.md) now contains this next source.
It consumes the same packed layout and uses FP16 activations, an ordered FP32 accumulator, and FP16 outputs.
Its [intake checks](../bench/problems/awq_gemv/intake-checks.json) identify format conversion admission, bounded variable shifts, and ordered-fold native observation as shared extensions.
The one-column FP32 control passes admission, output-fold mapping, complete modeled checks, and fresh replay.
Complete these shared extensions before full native validation and performance search.
Use feedback to select shared tiling, data reuse, vector transport, reduction, or matrix-instruction work.
Tensor instructions require their own target contracts and numerical refinement evidence before a pass can use them.
The existing A100 execution model supplies the common memory, participant, and progress structure.

## Wide performance checkpoint

The [wide package](../bench/problems/awq_dequantize/wide/README.md) uses a 4096-by-4096 matrix and 128-row quantization groups.
Its flat packed-word loop requires the shared [remainder admission rule](INDEX_REMAINDER_ADMISSION.md).
The existing grouped mapping pass handles its eight output columns per word.
The package retains the original arithmetic policy and two-byte FP16 alignment contract.

The matched benchmark uses the exact pinned vLLM dequantization kernel and the same resident data.
Graph batches reduce per-launch Python submission gaps.
The [report](../bench/problems/awq_dequantize/wide/optimizations/baseline/REPORT.md) gives launch choices, full byte comparisons, raw samples, and code inspection.
Use its memory instruction evidence to scope the next shared FP16 vector-transport work.

## Canonical FP16 transport checkpoint

The [public packet consumer](../src/forms/fp16_packet/README.md) now accepts canonical adjacent serial load and store groups.
It retains decoded scalar instruction paths, total admission, exact source refinement, and fresh replay.
Actual-address guards preserve the existing two-byte caller alignment domain.
The separate copy and reversal evidence covers native transport through the public artifact workflow.

The current AWQ body interleaves arithmetic, scale reads, and output writes.
The public `memory.store.sink` pass supplies checked adjacent store movement through complete serial sequences and typed loops.
Eight moves and grouped mapping now compose on both original AWQ sources.
Shared `memory.load.hoist` and `sequence.readonly.swap` now move independent loads and their index calculations.
The load-scheduling study collects the first two scale lanes through the public compiler.
The shared [batch scheduler](../src/forms/batch_schedule/README.md) now collects all eight scale loads and output stores in one checked request.
The full-lane study retains the original small FP16 and FP32 sources and caller contracts.
The public zero-index and lane-rematerialization consumers now prepare canonical indices.
The serial packet study prepares stores first, then loads, using both original formats.
Its FP16 candidate forms scale-load and output-store packets.
Mapped packet integration and wide performance validation are complete.
The [AWQ optimization report](AWQ_OPTIMIZATION_REPORT.md) explains the full sequence, latency graphs, and costs.
Local store/pure and store/disjoint-load movement proofs provide reusable execution laws.
The shared scheduling consumer derives parameter-view separation from contract clauses and preserves completion and observations throughout the complete body.
The shared serial re-intake constructor carries checked caller evidence through large-buffer rewrites.
The selected wide packet launch measures 31.512 microseconds, against matched pinned vLLM at 30.680 microseconds.
The fresh scalar control measures 133.760 microseconds, giving a 4.24 times speedup from the combined pipeline.
The [wide packet report](../bench/problems/awq_dequantize/wide/optimizations/packets/REPORT.md) retains the exact measured artifacts and comparison scope.
