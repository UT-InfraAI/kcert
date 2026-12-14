# Exact INT4 dequantization FMA lowering

The registered `integer.pack_int4_fp32` decoder now enables a checked native FMA
plan for a following FP32 multiply/add. The serial source retains its original
multiply, rounding and add. Native emission contracts that pair only when the
executed source prefix proves that the first factor is widened FP16 and the
second is an exact raw INT4 code. The input contract and numerical policy stay
unchanged.

An FP16 value times an integer from 0 through 15 is exactly representable in
FP32. The [reviewed half-product FMA law](../src/spec/numerics/HalfProductFma.v)
therefore equates the modeled multiply/add and FMA. The INT4 code is also exactly
representable in FP16, which supplies the second half-valued operand witness.
The law covers the modeled exceptional values and signed zeros as well as finite
values. CUDA NaN-payload correspondence remains an external native premise;
performance validation uses complete bit comparisons on finite inputs.

The [source floating-point domain](../src/analyses/correspondence/SourceFloatingPointFacts.v)
combines executed floating definitions with source integer/load provenance.
It carries equations through conservative loop and branch entry while retaining
only valid memory facts. [ExactDequantFma.v](../src/analyses/int4/ExactDequantFma.v)
checks the actual source point for every physical thread case. The scale must
come from `FloatExtend`; the nibble must come from a checked raw decoder and its
actual mask/shift/load chain. The product and add must match their executed
operand definitions. Unknown precision or unsupported shapes leave the original
native arithmetic intact.

The compiler derives the plan from source data. No external precision witness or
proof object is accepted. Plan membership and lookup theorems connect each native
replacement to the actual checked source point. The
[mathematical instantiation](../src/analyses/numerics/ExactDequantFmaLaw.v) reuses the
existing half-product law under the same reviewed Flocq foundations. The generic
checker and conditional soundness proofs remain closed; the numerical registry
records the two instantiated theorems without adding axioms.

[NormalizedPrinter.v](../src/emit/NormalizedPrinter.v) applies the checked plan only
in native emission. Source admission, source evaluation and pass certificates
retain the original program. Ordinary replay and build receipts bind the new
compiler and exact emitted bytes. Downstream lowering, ABI, driver and device
correspondence remain the same explicit external premises as other native
packed operations.

The current recognizer accepts `scale * code + addend` in that operand order.
It does not infer a half-valued result from arbitrary FP32 arithmetic. For
example, with `scale = 1 + 2^-23`, `code = 3`, and `addend = -3`, the separate
FP32 operations produce `2^-21`, while FMA produces `3 * 2^-23`. The regression
suite checks this counterexample and confirms that the compiler refuses fusion
for the FP32-derived factor.

Run `make int4-dequant-fma-regression`. The tests exercise GPTQ and a separate
two-output pointwise dequantizer, source immutability, fresh replay, full model
observations and unsafe-factor refusal. The shared native pipeline runner also
checks the pointwise body, GPTQ's complete initialized bytes and external guards:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 test/local/check_source_pipeline_native.py \
  --output outputs/source-pipeline/fused-native
```
