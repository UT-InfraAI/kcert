# A100 TF32 rounding and TF32 MMA envelope

Status: model, device premise, and native evidence.

> **Subnormal operands are excluded** (`mma_tf32_operandb`, [Tf32Numerics.v](../src/spec/target/Tf32Numerics.v)). On both A100 and Hopper hardware, a dot in which a subnormal A or B operand multiplies a large partner can exceed the envelope:
> - A100: 113 of 563,072 outputs, needing up to 213 allowances instead of 10;
> - H100: 588 of 2,365,312 outputs, needing up to 315 instead of 11.
>
> The case set below has no such tile: its subnormal products are all below about `2^-117`, within the noise term. Every tested tile with zero-or-normal operands satisfies the envelope on both devices. The evidence, with reproducer tiles, is in the [H100 premise record](validation/h100_device_premises/README.md). The hardware does not flush these operands; the premise therefore covers zero-or-normal operands only, and guard-free kernels carry the no-subnormal condition as a caller precondition.

This chapter defines two parts:

1. The declared rounding `tf32-rna/v1`. It is a total function on FP32 words and needs no device premise.
2. The device premise `a100_mma_tf32_numerical_conformance` for one instruction:

```text
mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32
```

The definitions are in [Tf32Numerics.v](../src/spec/target/Tf32Numerics.v).
The A100 constants are in [MmaTf32Numerics.v](../src/spec/profiles/a100_v0/MmaTf32Numerics.v).
The host mirror is [mma_tf32_contract.py](../runtime/numerics/mma_tf32_contract.py).

## Why TF32

The pinned KernelBench evaluator sets no precision flags.
With PyTorch defaults, `torch.backends.cudnn.allow_tf32` is true.
cuDNN therefore runs FP32 convolutions on TF32 tensor cores.
Reference measurements show that strict FP32 results fail the pinned `allclose(1e-4)` criterion against that reference on about 20% of outputs.
A host emulation that rounds both operands with `tf32-rna/v1` and accumulates the exact products in FP32 has no violations.

## Declared rounding `tf32-rna/v1`

`tf32_rna_word` maps an FP32 word `w` to a TF32 word, which is an FP32 word whose 13 low fraction bits are zero:

| Input class | Result |
| --- | --- |
| Not NaN | `(w + 0x1000) & 0xffffe000` |
| NaN | `0x7fc00000` |

The first row rounds to nearest, with ties away from zero.
The carry can enter the exponent field.
Thus magnitudes from `0x7f7ff000` round to infinity, and infinities do not change.
Subnormal words round in the same way, and `0x1` rounds to zero.

A source writes this rounding with strict integer primitives: `arith.bitcast`, `arith.andi`, `arith.cmpi`, `arith.addi` and `arith.select`.
A kernel executes the same operations.
Thus the rounding adds no target premise.

The compiled laws are:

| Law | Result |
| --- | --- |
| `tf32_nan_wordb_spec` | The integer NaN test agrees with the FP32 classification |
| `tf32_rna_word_valid` | The result is a valid FP32 word |
| `tf32_rna_word_tf32` | The result is a TF32 word |
| `tf32_rna_word_not_nan` | A non-NaN word does not round to a NaN |
| `tf32_rna_word_fixed`, `tf32_rna_word_idempotent` | Rounding does not change a non-NaN TF32 word, and rounding twice equals rounding once |

### Relation to `cvt.rna.tf32.f32`

The native probe tests `cvt.rna.tf32.f32` on all 2^32 FP32 words.
For every non-NaN word, the instruction result equals `tf32-rna/v1`.
For a NaN word, the instruction only clears the 13 low bits.
Thus a NaN whose payload is only in those bits becomes an infinity.
For that reason, KCert kernels use the integer operations, not `cvt`.

## MMA envelope

The relation applies to one scalar output of the instruction.
The output combines eight products `A[k]*B[k]` and one seed `C`.
Values are integers in units of `2^-298`, the square of the smallest FP32 subnormal value.
Thus every product of two FP32 operands is exact.

```text
ideal = 2^149 * units(C) + sum(units(A[k]) * units(B[k]), k = 0..7)
T     = abs(2^149 * units(C)) + sum(abs(units(A[k]) * units(B[k])), k = 0..7)
E(0)     = 0
E(j + 1) = E(j) + ceil((T + E(j)) / 2^23) + 2^172
```

| Parameter | A100 value | Purpose |
| --- | --- | --- |
| Inner dimension | 8 | Products for each output |
| Denominator | `2^23` | One FP32 unit of the norm for each allowance, without a rounding-mode assumption |
| Absolute noise | `2^172` units (`2^-126`) | Loss of subnormal intermediate values |
| Allowances | 10 | Conservative count for one instruction |
| Maximum | `(2^24 - 1) * 2^402` units | Largest finite FP32 magnitude |

The guard `mma_tf32_guardb` accepts an input under these conditions:

- Each A and B entry is a finite TF32 word that is zero or normal (`mma_tf32_operandb`); subnormal words are rejected.
- C is a finite FP32 word.
- `T + E(10)` is not more than the maximum.

For an accepted input, the premise states that the native result is finite and `abs(2^149 * units(D) - ideal) <= E(10)`.
The ten allowances are a model choice.
They do not describe ten physical rounding operations.

### The premise

```coq
Definition mma_tf32_numerical_conformance parameters (native:mma_tf32_dot->Z->Prop) : Prop :=
  forall input actual, mma_tf32_guardb parameters input=true -> native input actual ->
    mma_tf32_output_envelope parameters input actual.
Definition a100_mma_tf32_numerical_conformance :=
  mma_tf32_numerical_conformance a100_mma_tf32_envelope_parameters.
```

This is a definition, not an `Axiom`.
A theorem that uses it states it as a hypothesis.
The relation constrains each scalar output only through its exact ideal and its norm.
It does not specify an accumulation order, an internal width or a rounding mode inside the instruction.

### Chained instructions

A contraction of `8*S` terms uses `S` instructions, and each result is the seed of the next instruction.
`mma_tf32_chain_error` proves this bound, with no other hypothesis:

```text
abs(2^149 * units(D_S) - (2^149 * units(C_0) + sum of all products))
  <= accumulation_error_budget (10*S) 2^23 2^172 T_total
```

`T_total` is the norm over all the products and the first seed.
For the Conv1d contraction (192 terms), `S = 24` and the budget has 240 allowances.
`mma_tf32_source_endpoint_budget` combines this bound with a source error bound at the same exact ideal.
`mma_tf32_fallback_exact` keeps the exact source result when the guard fails.

### Behavior outside the guard

The probe records these native results. The premise does not include them.

| Input | Observed A100 result |
| --- | --- |
| NaN operand or seed | `0x7fffffff` |
| Infinity times a nonzero finite value | Infinity |
| Infinity times zero, or opposite infinities | `0x7fffffff` |
| Finite inputs with a sum above the FP32 range | Infinity |
| Operand with nonzero low 13 bits | The instruction uses only the 19 high bits |

A pass must use an exact fallback for inputs outside the guard.

### Input range

The premise is unchanged by the input-range precondition (request).
It never mentions `2^56`: its guard is per instruction, with finite TF32 operands and `T + E(10)` at most the FP32
maximum.

- **The old way.** The kernels kept every instruction inside that guard with a runtime operand guard
  (`|rna w| < 2^56`) and an exact fallback.
- **The guard-free kernels.** They keep it with a caller precondition instead: every operand word finite with
  `|x| < 2^54` (a v2 contract value premise), and at most `2^16` K positions per GEMM chain.
- **Why that is enough.** Then the norm of a chain is at most `2^422` units, and
  `L + E(10*8192, L) + E(10, ...)` stays below the maximum (`tmf_mma_headroom`). So every instruction input of such
  a chain is inside the premise's guard.
- **What is not covered.** Inputs outside the range (overflow, infinity, NaN) have no guarantee. They need no
  fallback, because the theorems do not cover them.
- **Subnormals.** The premise does not cover subnormal operands. The kernel guard checks
  them (`tc_okb`): a tile with a subnormal word publishes the exact source chain. The guard-free forms take
  "no operand word is subnormal" as a caller precondition (the `no-subnormal` value premise).

## Native evidence

[check_a100_mma_tf32_envelope.py](../test/native/check_a100_mma_tf32_envelope.py) runs [a100_mma_tf32_envelope.cu](../test/native/a100_mma_tf32_envelope.cu) on GPU 1:

- It tests `cvt.rna.tf32.f32` on all 2^32 words against the rule above. There are no mismatches.
- It shows that the instruction ignores the 13 low operand bits.
- It runs 4,143 accepted tiles, with 530,304 scalar outputs. These include the fragment basis, signed zeros, subnormal operands, products and seeds, unit-seed alignment and cancellation, term position, and 4,096 random tiles with exponent spreads from 0 to 40.
- Every output satisfies the envelope. The largest error is 32.4% of its budget.
- All 2,048 outputs of exactly representable tiles are bitwise exact, so the fragment layout agrees with PTX.
- The guard rejects 7 tiles: NaN, infinity, a non-TF32 operand, missing headroom and a large cancellation that has no headroom.

The SASS contains `HMMA.1688.F32.TF32`.
The [validation record](validation/tf32_mma_model/README.md) keeps the report and reproduction command.
This finite evidence does not prove the premise for all inputs.

### H100 (`h100_mma_tf32_numerical_conformance`)

`--profile h100@v0` runs the same probe for `sm_90a` against the H100 envelope (11 allowances) ([record](validation/h100_device_premises/README.md)).

- **Recorded case set:** 4,143 tiles and 530,304 outputs, with 0 violations. The largest error is 15.8% of the budget, and no output needs more than 2 allowances. The conversion sweep, the low-bit check and the rejected tiles give the A100 results.
- **Added subnormal-operand tiles (`--subnormal-products`):** they violate the envelope, as on the A100 (see the status note above).

## Trust boundary

The premise is a row of the [external correspondence](SOURCE_REFINEMENT_MODEL.md#external-correspondence) table.
It applies only to programs that use the TF32 MMA path.
Strict FP32 sources and all other passes do not depend on it.

## Consumer

`contraction.tf32_mma/v1` is the registered consumer. [TF32 contraction](TF32_MMA_CONTRACTION.md) describes the kernel, and `source_api_tf32_mma_refinement` in [Tf32MmaNativeRefinement.v](../src/numerics/output/Tf32MmaNativeRefinement.v) carries the premise as a hypothesis.
The theorem composes S chained instructions with `mma_tf32_chain_error` and combines the result with the sequential source chain bound `tf32_chain_error` ([Tf32SourceChain.v](../src/analyses/numerics/Tf32SourceChain.v)).
