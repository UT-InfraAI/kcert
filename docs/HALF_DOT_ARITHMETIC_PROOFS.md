# Arithmetic proofs for FP16 dot operands

Status: shared arithmetic and prefix proofs implemented.

The AWQ GEMV source computes each weight in FP16.
It extends the weight and activation to FP32, multiplies them, and adds the product to an FP32 carry.
It converts the final carry to FP16 before storage.
The shared proofs now cover these arithmetic operations and the independence of the operand prefix from the carry.

## Follow one source term

This excerpt shows the arithmetic structure.
The actual source also contains the instructions that decode a packed weight and apply its FP16 scale.

```mlir
%weight32 = arith.extf %weight : f16 to f32
%activation32 = arith.extf %activation : f16 to f32
%product = arith.mulf %activation32, %weight32 : f32
%next = arith.addf %carry, %product : f32
```

The existing [source-dot checker](HALF_DOT_SOURCE_COUPLING.md) derives the operand bindings and actual operation equations from successful source execution.
The arithmetic laws consume the same pure operation equations.
The subsequent [source numerical trace checkpoint](HALF_DOT_NUMERICAL_TRACES.md) now connects those interfaces through actual `eval_floating` executions.

## Exact widening and multiplication

Every finite FP16 value fits exactly in FP32.
An FP16 significand has at most 11 bits.
Multiplying two FP16 significands needs at most 22 bits.
FP32 has 24 significand bits and enough exponent range for these products.

The [widening and product proofs](../src/spec/numerics/HalfProducts.v) derive finite, exact results from actual conversion and multiplication equations.
They require no separate product-exactness or overflow-headroom premise.
The input premises require finite FP16 values.
NaNs and infinities require the exceptional-value path of a subsequent transformation.

For example, the smallest positive FP16 subnormal is `2^-24`.
Multiplying two such values after widening produces exactly `2^-48` in FP32.
Multiplying two maximum finite FP16 values produces exactly `4,290,774,016` in FP32.

Widening preserves the sign of zero.
Real-value equations map both zero signs to zero.
These equations establish numerical correspondence; a transformation must also satisfy the selected observation relation.

## Accumulation remains on the product grid

Use `2^-48` as the unit for products and carries.
Write a carry as `c * 2^-48` and a product as `p * 2^-48`.
The [grid proof](../src/spec/numerics/FloatingGrid.v) establishes that rounding an integer multiple of this unit produces another integer multiple.

For an actual FP32 addition, `compute_add_product_grid` derives:

```text
result = next * 2^-48
2^24 * abs(next - (c + p)) <= abs(c + p)
```

The theorem requires finite grid operands, the actual addition equation, and overflow headroom.
It derives grid membership for the result.
The previous [scalar rounding theorem](SCALAR_ROUNDING_PROOFS.md) required that result fact as a premise.

`float_add_accumulation_step` uses this law to extend a shared `rounded_accumulation` trace.
The [source numerical trace consumer](HALF_DOT_NUMERICAL_TRACES.md) now derives each term, the initial zero carry, and the ordered term count.
Proved integer guards establish its finite headroom conditions.

## Output conversion includes underflow

The final FP32-to-FP16 conversion introduces rounding error.
The [output proofs](../src/spec/numerics/FloatingOutput.v) connect the actual conversion to its stored-output budget.
They include gradual underflow and require FP16 overflow headroom.

For input `v` in product units and output `h` in FP16 storage units, the proved local bound is:

```text
2048 * abs(2^24 * h - v) <= abs(v) + 2048 * 2^23
```

The `2^23` allowance represents half of the smallest FP16 subnormal in product units.
For example, `2^-25` rounds to positive zero under nearest-even rounding.
The actual error is `2^-25`, which this allowance covers.

`half_dot_stored_budget` combines an accumulation trace with the actual final conversion.
`finite_dot_stored_outputs` combines source and candidate traces against one ideal sum.
It derives the existing output relation for a positive term count.
An empty reduction needs its existing exact path to preserve the original initial binding.

## Changing the carry preserves the operand prefix

The source prefix can contain scalar instructions, floating instructions, and loads.
The checker excludes the carry identifier from their operands and results.
This exclusion also covers load views, load indices, and fresh result bindings.

The [prefix transport proof](../src/analyses/halfdot/HalfDotPrefixTransport.v) relates environments that agree at every identifier except the carry.
It transports successful prefix execution and retains the same memory and remaining fuel.
The operand results remain equal.
Each environment retains its own carry binding, including its type and bits.
The operand specialization also requires that both operand identifiers differ from the carry.

For example, one environment can contain an FP32 negative-zero carry.
Another can contain an FP16 carry with value one.
The checked prefix produces the same dequantized operands in both environments.
This theorem supplies one shared requirement for changing accumulator precision.
Candidate admission and numerical refinement remain separate requirements.

## Validation and next integration

Run the four proof regressions:

```sh
make half-dot-arithmetic-regression
```

The regressions cover exact products, grid addition, cancellation, rounding ties, subnormals, exceptional values, changed carries, and fresh-binding failure.
The numerical audit records exact dependencies for every new mathematical declaration.
All use the same four reviewed [mathematical foundations](FLOATING_FOUNDATIONS.md).
The prefix proofs have zero global axioms.

The [next source checkpoint](HALF_DOT_NUMERICAL_TRACES.md) constructs a finite numerical trace from the actual unit-step source callback execution and proves arbitrary-precision integer guards.
Production integration must emit faithful native guards and supply a complete exact fallback under the original caller contract.
If a guard fails after approximate accumulation, recompute the complete original output.
Then connect numerical candidates to registry entries, replay, receipts, and native validation.

Native scalar FP16 FMA uses the repaired one-round route ([FP16 FMA guide](FP16_FMA_GUIDE.md)).
The [approved MMA envelope](A100_MMA_NUMERICAL_ENVELOPE.md) has a separate target premise and requires complete policy binding.
This checkpoint adds no native timing result.

The validation record binds the tested code, build identity, regression coverage, and audit results.
