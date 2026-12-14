# Paired INT4 decode

`integer.pack_int4_decode/v1` replaces two adjacent signed i32-to-FP16
conversions with one native packed decode. The pass checks both integer
expressions in their current source context. It needs the approved packed FP16
capability and a one-dimensional, statically known launch with 64-bit indices.

## Source pattern

Each conversion must consume a difference of two unsigned nibbles:

```mlir
%w0 = arith.shrui %word0, %shift0 : i32
%z0 = arith.shrui %zero0, %shift0 : i32
%wn0 = arith.andi %w0, %mask : i32
%zn0 = arith.andi %z0, %mask : i32
%d0 = arith.subi %wn0, %zn0 : i32
// The second lane computes d1 with its own source loads and shift.
%h0 = arith.sitofp %d0 : i32 to f16
%h1 = arith.sitofp %d1 : i32 to f16
```

The source must establish a mask of 15, equal addresses for the two weight
loads, and equal addresses for the two zero-point loads. Both shifts within a
lane must agree. The first shift must be in `[0,16)`. The second shift must be
the first shift plus 16. These facts hold for every physical participant.

The checker derives affine expressions from source constants and GPU queries.
It keeps the block coordinate symbolic and checks each thread coordinate.
It supports checked division, remainder, unsigned casts, and capture aliases.
Readonly branches can use different local names. The checker analyzes each
branch and requires equal exported facts before it carries them forward.
Integer width checks rule out wraparound in the address identities.
The initial division rule needs coordinate coefficients divisible by the
constant divisor. A smaller launch grouping can fail this check even when a
stronger arithmetic analysis could prove the pair safe. The AWQ recipe uses
eight-way initial coalescing to expose affine word addresses.
A possible write clears the load facts. Unsupported facts cause refusal.

## Use the pass

```python
from runtime.search.source_structure import emitted_operation_paths

site = emitted_operation_paths(c.emit(), "arith.sitofp")[0]
c.apply(c.propose("integer.pack_int4_decode", site))
emission, receipt = c.artifact()
```

A path is a proposal. The compiled pass checks the source at that path.
No integer or string parameters are accepted. A rejected request leaves the
current stage unchanged.

The AWQ builder searches the conversion sites and keeps accepted pairs:

```sh
python bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-paired --flat-scopes --pack-int4 --pack-half2 --tile
```

## Correctness connection

The typed macro keeps the two original scalar conversions as its reference.
The existing complete decoded-stage checker transfers source execution,
completion, caller conditions, and the numerical history through this exact
reference expansion. It checks the complete decoded candidate.

The native arithmetic lemma connects the checked source operands to a packed
shift, mask, bias, and `add.rn.f16x2`. Each lane gives the exact integer difference
converted to FP16. This range contains only small finite integers, so the packed
decode adds no numerical error. FP32 carries and the selected output policy
stay equal to the current stage.

Module emission checks every paired macro against the current decoded source.
This check runs again after later transformations. It also checks live i32
native inputs, fresh result bindings, and unique helper names. The old direct
macro renderer refuses a paired decode without source context.
Native compiler and device conformance remain explicit premises.

## File map

| File | Role |
| --- | --- |
| `Rewrite.v` | Find the pair, check static facts, and construct the macro |
| `Extension.v` | Register the pass for serial source stages |
| `../../core/OwnedInt4PairRule.v` | Owned-stage rule for owned launch stages |
| `../../spec/ir/NormalizedInt4Pair.v` | Typed macro and original scalar expansion |
| `../../analyses/affine/EuclideanAffine.v` | Exact static address arithmetic |
| `../../analyses/correspondence/SourcePointFacts.v` | Facts from actual successful source prefixes |
| `../../analyses/int4/StaticInt4PairSoundness.v` | Checked layout implies actual operand values |
| `../../analyses/int4/NativeInt4Pair.v` | Packed result equals source conversion payloads |
| `../../analyses/int4/NormalizedInt4Validation.v` | Recheck every macro before module emission |
| `../../test/ir/PairedDecodeFactsRegression.v` | Acceptance and refusal examples |
| `../../test/compiler/test_int4_pair_source_api.py` | Public pass, composition, and replay tests |

The arithmetic, prefix, load, and alias proofs are shared compiler components.
The AWQ kernel supplies ordinary source code and pass proposals.

The [AWQ study](../../../docs/PAIRED_INT4_DECODE.md) records the matched latencies,
source checks, native validation, and construction costs.
