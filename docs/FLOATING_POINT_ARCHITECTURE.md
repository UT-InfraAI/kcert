# Floating-point architecture and correctness

Floating-point support has representation, reference arithmetic, target outcomes, source admission, and observation layers.
Each layer has a distinct semantic responsibility.
The [FP32 tutorial](FP32_POINTWISE_GUIDE.md) shows their current public integration.

## Representation and storage

FP16 and FP32 values retain explicit representation bits.
Classification recognizes signed zeros, finite values, subnormals, infinities, and NaNs.
Typed storage encodes and decodes those bits through the byte model.
Loads, stores, access events, and visibility reconstruction preserve actual stored representations.

An integer `i32` and an FP32 value both occupy four bytes.
Their arithmetic interpretations differ.
The memory layer retains the format needed to connect storage to typed execution.

## Reference arithmetic

The implemented reference supplies addition, multiplication, FMA, comparison predicates, and supported integer/format conversions.
Rounding modes and operation attributes determine the result.
The numerical foundation policy permits exact reviewed Flocq dependency sets.
Representation, transport, and strict proof audits retain their separate requirements.

Public source admission currently accepts nearest-even FP32 addition and multiplication with empty fast-math flags.
It also accepts positive zero, ordered less-or-equal comparison, select, and exact memory transport.
FMA, conversions, FP16 source arithmetic, and scalar FP parameters need further public admission integration.

## Why expression changes need proofs

FP32 operations round intermediate results.
Changing expression structure can therefore change final bits.
For representable `x = 1 + 2^-23`, `y = 1 - 2^-23`, and `z = -1`, consider:

```text
separate multiply, then add: round(round(x*y) + z) = +0
fused multiply-add:          round(x*y + z)        = -2^-46
```

The multiplication rounds its product to one before the separate addition.
FMA rounds once after the combined exact operation.
A fusion pass needs its selected numerical relation and target instruction contract.
A reassociation or reduction-tree pass similarly needs an explicit numerical proof.

## Reused GPU execution structure

Floating arithmetic uses the same launch coordinates, allocation identities, ownership, barriers, scheduling, and byte visibility interfaces.
Typed scalar bindings and primitive dispatch connect its operations to structured execution.
Control dependent on floating comparisons must still satisfy admission and progress conditions.
Barrier control must additionally satisfy collective uniformity.

The selected initial floating machine model integrates scalar FP16/FP32 semantics and permitted numerical outcomes.
Its universal FMA source families and conditional acceptance are model-level capabilities.
The current public compiler exposes the narrower source fragment listed in the reference.

## Target numerical outcomes

A target contract relates a reference arithmetic operation to permitted native instruction results.
It specifies supported formats, modes, subnormal behavior, and NaN alternatives.
The A100 scalar instance has explicit capability data and external instruction correspondence premises.
A GPU name or metadata flag alone supplies no instruction-refinement proof.

Arithmetic NaN outcomes can permit different encodings.
Storage transport retains exact bits.
Non-NaN results follow the selected numerical relation.
[Permitted execution](FLOATING_EXECUTION_MODEL.md) explains the modeled choice relation and typed observations.

## Public modeled and native policies

| Layer | Current relation |
| --- | --- |
| Modeled source and pass composition | Exact deterministic reference observations |
| FP transport native comparison | Exact stored bits |
| Supported FP32 arithmetic native comparison | Exact non-NaN outputs; permitted NaN classification differences in active arithmetic result cells |
| Other caller bytes in those comparisons | Exact bytes under the stated comparison coverage |

The native descriptor derives arithmetic output argument positions from the immutable source.
It supports flat FP32 elementwise loops and rectangular row-major loops with a positive constant pitch.
The rectangular descriptor multiplies the caller row count by the source pitch to obtain active output elements.
Other arithmetic source structures can be admitted while lacking native observation support.
The [FP32 guide](FP32_POINTWISE_GUIDE.md#descriptor-scope) gives the descriptor schemas and exact limits.

Universal numerical source coupling remains open in the generic compiler.
It must relate reference states to permitted-choice states for every admitted source in its fragment.
Instruction, control, memory, observation, and pass-composition proofs must retain that relation.
Finite native comparator success supplies recorded-instance evidence.

## Approximation and composition

An approximate transformation needs a defined observation relation and proof of its composition behavior.
Pairwise error tolerances can accumulate across transformations.
A transitive policy or explicit error budget must account for that accumulation.
Current registered passes preserve arithmetic expression order and exact modeled results.

## Extension sequence

Choose a needed source operation or transformation from a prepared workload.
Retain its attributes in normalization and bind them to actual semantic operations.
Extend total admission and typed observations through shared rules.
Prove numerical coupling and transformation preservation for the accepted fragment.
Connect target outcomes, backend settings, and native comparison coverage.

BF16, packed quantization, warp collectives, tensor instructions, and asynchronous copies require further capability contracts.
For AWQ, quantized source computation defines execution preservation.
Accuracy relative to unquantized weights needs its separate specification.
The [roadmap](COMPILER_REFERENCE.md) records the relevant extension gates.

## Proof and native evidence

Use [numerical foundations](FLOATING_FOUNDATIONS.md) for the exact reviewed dependency policy.
Use [model references](MODEL_REFERENCE.md) for representation, arithmetic, conversion, SSA, and execution theorem guides.
Use [reproduction](REPRODUCTION_GUIDE.md) for formal and actual native checks.
External compiler and device correspondence remain explicit acceptance premises.
