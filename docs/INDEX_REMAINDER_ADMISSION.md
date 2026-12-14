# Bounded unsigned index remainder

The compiler derives a bounded remainder from `arith.remui` on an index and a positive source constant.
Serial admission and mapped admission use the same shared rule.
The [scalar semantics](../src/spec/ir/ScalarSemantics.v) already define unsigned remainder.
The [shared proof module](../src/analyses/admission/IndexRemainderAdmission.v) connects that operation to admission facts.

## Example

```mlir
%columns = arith.constant 512 : index
%column = arith.remui %word, %columns : index
```

For a defined index `%word`, the checker derives `0 <= %column < 512`.
A later checked load can use this interval to establish its byte bounds.
The wide AWQ source uses this expression for packed-column indices in zeros and scales.
The rule also supports circular lookup indices and flat matrix traversals.

## Checked conditions

The numerator has a nonempty, nonnegative interval within the portable signed index range.
The divisor fact is a singleton positive constant.
Its singleton endpoint fits the same index range.
The operation has two index operands, an index result, and empty properties.
The result identifier must be fresh.
Zero divisors, variable divisors, missing intervals, and unsupported bounds are refused.

## Proof chain

| Definition or theorem | Responsibility |
| --- | --- |
| `derive_index_remainder_fact` | Check operand intervals and return `[0, divisor)` |
| `index_remainder_eval` | Relate scalar execution to unsigned integer remainder |
| `derived_index_remainder_total` | Establish a defined result and its derived interval for all modeled environments |
| `generated_index_remainder_rule_total` | Connect actual instruction execution, fresh binding, and environment facts |
| `generated_index_division_rule_total` | Compose quotient and remainder rules through the existing shared bounded-index path |

[IndexSequenceAdmission.v](../src/analyses/admission/IndexSequenceAdmission.v) integrates this evidence into `index.bounded/v1`.
The normalized emitter accepts `arith.remui` through its existing typed primitive printing path.
The implementation adds no target contract or numerical policy.
All new production proofs are shared compiler proofs.

## Tests

[Formal regressions](../test/problem/IndexRemainderRegression.v) cover exact values, poison and zero behavior, intervals, portability, and refusal paths.
[Public regressions](../test/compiler/test_index_remainder_source_api.py) cover serial execution, grouped mapping, tails, complete bytes, and fresh replay.
The wide package also tests compact buffers, large source capacities, and bounded modeled observation windows.

```sh
make index-quotient-regression
python3 test/compiler/test_index_remainder_source_api.py
```
