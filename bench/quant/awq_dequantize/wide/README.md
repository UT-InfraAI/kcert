# Wide FP16 AWQ dequantization

This package evaluates a 4096-by-4096 weight matrix with quantization groups of 128 rows.
The source reads packed INT4 weights, direct packed zero points, and FP16 scales.
It writes a row-major FP16 matrix.
The [format record](format.json) fixes the dimensions, packing order, arithmetic order, and pinned reference.
The earlier [eight-column package](../README.md) keeps its own source, contract, and results.

## Source and contract

The input MLIR has one serial loop over packed words.
Each word contains eight logical output columns.
The nibble order is `0, 4, 1, 5, 2, 6, 3, 7`.
The loop accepts an active word count from zero through 2,097,152.
An active count can end within a matrix row or a quantization group.

```text
packed_columns = 512
group_words = 128 * packed_columns
zero_index = (word // group_words) * packed_columns + word % packed_columns
output_index = word * 8 + lane
scale_index = zero_index * 8 + lane
output[output_index] = round_f16(convert_i32(q - z) * scales[scale_index])
```

The source has eight explicit lane bodies and empty fast-math flags.
Integer differences lie between minus 15 and 15; conversion to FP16 is exact.
The multiplication uses nearest-even rounding.
The caller contract accepts the existing floating input domain, including NaN storage.
The performance oracle uses finite stored scales, with signed zeros, subnormals, maximum finite values, and overflow products.
The [small package](../README.md) retains separate native arithmetic-edge evidence.

Weights and zero points require four-byte alignment.
Scales and output require two-byte alignment.
Each input is initialized across its static view.
Each input allocation is separate from the output allocation.
The three input views can alias when the contract conditions hold.

The [witness](witness.json) uses compact pattern buffers and an empty active traversal.
The runner creates seeded binary inputs under `outputs/awq-wide/inputs/`.
The performance caller writes all 16,777,216 output cells.
Independent comparisons check every allocation byte, including inactive output and guards.

## Compiler use

The shared remainder admission rule derives the bounded column-pack index.
The existing `loop.output-group/v1` pass maps each complete word body to an owner.
The scalar baseline retains the original operation order.
The packet study uses checked scheduling, index normalization, and guarded FP16 transport under the same caller domain.

```python
from bench.problems.awq_dequantize.wide.suite import load
from runtime.compiler.source import Compiler

source, contract, witness = load()
c = Compiler(source, contract, witness, device=device_uuid, request_timeout=180)
c.apply(c.propose("loop.output-group", [22], integers=[8192, 256]))
emitted_mlir, replay = c.artifact()
```

Use a fresh session with the same source, contract, and witness to replay the artifact.
Small modeled execution tests use a small launch and explicit observation windows.
Admission and refinement proofs cover the full declared caller domain.
The native runner uses the large selected launch and compares all bytes.

## Run

Build the public compiler on the pinned toolchain, then run:

```sh
python3 test/compiler/test_index_remainder_source_api.py
python3 test/local/test_awq_wide_reference.py
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/wide/experiment.py --stage measure
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/wide/experiment.py --stage validate
```

The measurement stage saves its selected shape.
The validation stage uses that shape when the measurement record exists.
A standalone validation run uses `108 x 256`.
The performance report contains the measured choices and evidence.

## Reference and timing

The reference is the pinned vLLM standalone dequantization kernel with its default `32 x 32` tile.
The exact upstream source retains its Apache-2.0 license and recorded SHA-256.
An import shim exposes installed Triton through `vllm.triton_utils`.
The kernel source stays unchanged.
The runner checks source and physical argument signatures before native launch.
Triton 3.6 adds two unused zero-size scratch-pointer slots; the adapter supplies explicit null pointers.

Both binaries use the same resident allocations and independent byte oracle.
Each comparison starts from the original caller bytes.
The reference uses its own grid, block, and dynamic shared-memory settings.
CUDA events measure a graph with 64 repeated launches, then divide the interval by 64.
This result includes graph scheduling and device launch costs.
Repeated graphs use a warm resident working set.
Synchronized host latency measures one direct launch through context synchronization.
Checking, replay, compilation, transfers, graph construction, and comparisons occur outside the timing samples.

Native comparisons supply finite conformance evidence.
External compiler and physical target refinement remain explicit acceptance premises.
Quantization accuracy against an unquantized model requires a separate evaluation.

## Checked packet optimization

The packet runner constructs its candidate through eight registered pass requests.
The selected `8192 x 256` launch measures 31.512 microseconds, against matched pinned vLLM at 30.680 microseconds.
The current scalar control measures 133.760 microseconds.
All three measured candidates pass the ten boundary cases and complete pre- and post-timing byte comparisons.
Read the full report for the pass sequence, exact artifacts, samples, and limits.

```sh
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/awq_dequantize/wide/optimizations/packets/experiment.py --stage measure --shape 8192 256
```
