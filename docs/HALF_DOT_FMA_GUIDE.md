# Exact FP32 FMA for widened FP16 dot products

Status: shared pass, arithmetic law, exact catalog, and public replay integration implemented.

The compiler can fuse a multiplication and addition when both multiplied values come from FP16 widening.
Every finite FP16 product fits exactly in FP32.
The separate multiply therefore introduces no rounding error.
The fused operation produces the same modeled result as the original addition.
The proof also covers signed zeros, NaNs, infinities, poison, invalid runtime values, and failed executions.

## Source and candidate

The recognized source has an FP32 loop carry and a read-only prefix that supplies two FP16 operands:

```mlir
%left32 = arith.extf %left : f16 to f32
%right32 = arith.extf %right : f16 to f32
%product = arith.mulf %left32, %right32 : f32
%next = arith.addf %carry, %product : f32
scf.yield %next : f32
```

The pass emits this candidate:

```mlir
%left32 = arith.extf %left : f16 to f32
%right32 = arith.extf %right : f16 to f32
%product = arith.mulf %left32, %right32 : f32
%next = math.fma %left32, %right32, %carry : f32
scf.yield %next : f32
```

Retaining `%product` preserves every source definition and the interpreter's fuel use.
This permits complete execution equality, including failed freshness checks and fuel exhaustion.
The native compiler can remove an unused product under its existing external correspondence contract.
Native validation must inspect the actual PTX to confirm this removal.

The pass preserves the loop bounds, induction variable, carry order, results, prefix, continuation, and caller signature.
For AWQ, the prefix retains the original rounded FP16 dequantization value.
The pass requests no new numerical allowance and requires no finite-input caller restriction.

## Use the pass

For a serial candidate, apply fusion and then apply output mapping:

```python
from bench.problems.awq_gemv.suite import load
from kcert import Session

source, contract, caller = load()
s0 = Session(
    source,
    contract,
    witness=caller,
    target="a100@v0",
    device="model-a100",
    allowed_policies=("exact", "fp16-rounded-dot/v1"),
)
stage = s0.stages()[0].id
site = [13, 2, 8]
s1 = s0.lower(stage, "floating.half-dot.fma", at=site)
s2 = s1.lower(stage, "loop.map_output_folds", at=[13], groups=1, block=32)

emission = s2.emit_one(stage)
recipe = s2.recipe()
replayed = Session.replay(source, contract, recipe, witness=caller, device="model-a100")
assert replayed.emit_one(stage) == emission
```

The site selects the reduction loop in this source.
An agent must obtain the corresponding path for another source.
The request uses version 1, stage `normalized-gpu`, and empty integer and string parameters.
The serial constructor checks the proposed source through shared admission and proves refinement along the selected nested loop path.
The same pass also accepts compiler-owned GPU stages.
Its contextual checker derives equations from preceding extensions and multiplication, including bodies with multiple loop carries and intervening guard instructions.
See the [owned rewrite guide](OWNED_EXACT_REWRITES.md#contextual-arithmetic-from-local-definitions) for an example and the proof interface.

Fusion is exact under `exact`, `fp16-rounded-dot/v1`, `fp32-rounded-dot/v1`, and `a100-mma-fp16/v1`.
The selected policy remains an immutable limit for future approximate steps.
The compiler rejects sources whose arithmetic or dependence structure fails the pass premises.

## Shared proof organization

| File | Responsibility |
| --- | --- |
| [HalfProductFma.v](../src/spec/numerics/HalfProductFma.v) | Prove actual raw-bit add/FMA equality after FP16 widening and exact FP32 multiplication |
| [HalfDotFmaExecution.v](../src/analyses/halfdot/HalfDotFmaExecution.v) | Lift an explicit arithmetic law through the read-only prefix and complete loop body |
| [HalfDotFmaPath.v](../src/domains/halfdot/HalfDotFmaPath.v) | Check unchanged program structure and lift equality through selected nested paths |
| [Rewrite.v](../src/forms/half_dot_fma/Rewrite.v) | Construct the normalized candidate |
| [Extension.v](../src/forms/half_dot_fma/Extension.v) | Re-admit the serial candidate and construct exact source-stage refinement |
| [SourceCatalog.v](../src/framework/SourceCatalog.v) | Describe, apply, and replay one explicitly supplied immutable catalog |
| [NumericalCatalog.v](../src/numerics/registry/NumericalCatalog.v) | Instantiate the arithmetic law with the existing reviewed mathematical foundations |

All 33 pass and structural analysis declarations are closed under the global context.
The 23 arithmetic declarations have individually audited dependencies under the existing four mathematical foundations.
The generic catalog contains 17 closed declarations.
The strict source registry and strict source API remain unchanged.

Floating-point sessions select the compiled numerical catalog at intake.
Integer sessions select the strict catalog.
Description, application, and final replay use the same selection.
The source identity binds its canonical catalog name and foundation list.
Candidate identities and numerical evidence retain this binding.
The opaque OCaml API exposes source and proposal data; its handles retain compiled proof evidence.

## Validation

The formal regressions include 43 examples and a 4,624-case raw-bit matrix.
They cover operand orders, exceptional inputs, failure paths, nested paths, and rejected changes to the prefix or loop header.
Public tests check all four policies, complete allocation observations, fusion followed by mapping, fresh replay, parameter rejection, and forged catalog evidence.
Native validation and performance records must bind fresh compiler-generated MLIR, PTX, and inspected cubin receipts.

```sh
make half-dot-fma-regression
make source-catalog-regression
python3 ci/check_assumptions.py
```

The [native AWQ checkpoint](../bench/problems/awq_gemv/optimizations/exact_fma/REPORT.md) records 42 complete checks, inspected FMA instructions, measured workflow costs, and a 3.1% device gain.
