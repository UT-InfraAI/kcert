# Numerical correctness

This page explains what KCert proves about floating-point results.
You will learn how the model represents FP16 and FP32 values, which transformations keep results bit-exact, how approximate paths get a proved error budget, and what the result labels on the [KernelBench results](../project/results.md) page mean.

## The source is the reference

KCert does not compare a kernel against "the mathematically ideal answer" or against PyTorch.
It compares each candidate against **your source program**, with the rounding that the source spells.
The source fixes the operation order, the rounding mode and every intermediate type.

This matters because floating-point arithmetic is not associative.
Changing the expression structure can change the final bits.
For example, with the FP32 values `x = 1 + 2^-23`, `y = 1 - 2^-23` and `z = -1`:

```text
separate multiply, then add: round(round(x*y) + z) = +0
fused multiply-add:          round(x*y + z)        = -2^-46
```

The multiplication rounds its product to one before the separate addition.
The fused multiply-add (FMA) rounds once.
So a pass that fuses, reorders or reassociates arithmetic needs a numerical proof.
A pass that keeps the arithmetic order needs none.

## Representation: bits are kept

The model stores FP16 and FP32 values as their exact representation bits.

- Classification recognizes signed zeros, finite values, subnormals, infinities and NaNs.
- Loads, stores, bitcasts and SSA transport copy the actual bits, including NaN sign and payload bits.
- Subnormals are kept (gradual underflow). Nothing is flushed to zero.

Strict FP32 addition, subtraction, multiplication, FMA, division, square root, conversions and comparisons are bit-exact against the IEEE 754 reference.
The reference is [Flocq](https://flocq.gitlabpages.inria.fr/), a Rocq library of floating-point arithmetic.
Each operation has a proof that it agrees with the Flocq definition for every valid input, including special values.

!!! note "Fast-math is refused"
    The compiler accepts floating-point operations only with empty fast-math flags and the default nearest-even rounding.
    Flags such as `nsz` or `contract`, and explicit rounding overrides, are refused at admission.
    The native backend also refuses `.approx` and `.ftz` PTX unless a source annotation declares them.

## NaN results

The PTX documentation leaves the bit pattern of an arithmetic NaN unspecified.
So KCert does not claim one fixed NaN encoding from the hardware.

- The deterministic model returns the canonical quiet NaN (`0x7fc00000` for FP32, `0x7e00` for FP16) for arithmetic NaN results.
- In output cells that come from arithmetic, the native comparison accepts any NaN encoding where the model has a NaN.
- Every other byte stays exact: non-NaN outputs (including the sign of zero), input bytes, inactive outputs and copied values.

A load or a store never changes NaN bits.
Only an arithmetic result can have a different permitted NaN encoding.

## Three kinds of numerical result

Every accepted candidate falls in one of three cases.

### 1. Exact

Most passes keep the arithmetic order of the source.
Examples are loop mapping, vectorization, tiling, staging through shared memory and the ordered FP32 GEMM.
For these passes the proof states that every output word equals the source word.
There is no device premise about arithmetic, because each step is the source's own strict operation.

### 2. Declared functions with a proved bound

Transcendental functions have no single correct answer in FP32.
KCert accepts them only when the source names a **declared profile** with an attribute, for example:

```mlir
%y = math.exp %x {kcert.arithmetic = "fp32-exp-approx/v1"} : f32
```

Each profile is a fixed graph of strict operations (or, for the hardware profiles, a named hardware instruction).
Its meaning is that graph, and a Rocq theorem bounds it against the real function.
An unannotated `math.exp` is refused.
See [math functions](../guides/math-functions.md) for the profiles and their bounds.

### 3. An output budget

Some fast paths change the arithmetic.
Tensor-core MMA instructions and parallel reductions are the main examples.
For these, the proof gives a per-output **budget**: a bound on the distance between the native word and the source word, as a function of the input data.

A budget theorem has this shape:

```text
for every caller allowed by the contract,
  every complete run of the kernel publishes each output once,
  and |native word - source word| <= budget(inputs)
```

The budget is first-order and explicit.
It adds the error of the source chain and the error of the native chain against the same exact real result.
The theorem states every device premise that it uses as a hypothesis.

You select a budget path with a **numerical policy** when you open a compiler session:

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='a100-tf32-mma/v1')
```

The default policy is `"exact"`.
Other policies include `"fp16-rounded-dot/v1"`, `"fp32-rounded-dot/v1"` and `"a100-mma-fp16/v1"`.
The session identity and the replay record bind the selected policy, so it cannot change silently later.

## Device envelopes for tensor cores

PTX specifies very little about tensor-core arithmetic.
For TF32 `mma.sync`, it says that accumulation has at least single precision, and that the order, rounding and subnormal handling are unspecified.
So KCert states each MMA instruction's behavior as an **envelope premise**: a named hypothesis that bounds each scalar result against its exact value.

| Instruction | Premise | Allowances per instruction |
| --- | --- | --- |
| A100 `mma.sync` m16n8k8 TF32 | `a100_mma_tf32_numerical_conformance` | 10 |
| H100 `mma.sync` m16n8k8 TF32 | `h100_mma_tf32_numerical_conformance` | 11 |
| Hopper `wgmma` m64nNk8 TF32 | `h100_wgmma_tf32_documented_conformance` | 20 (derived from the PTX wording) |
| A100 `mma.sync` m16n8k16 FP16 | `a100-mma-f16-m16n8k16-envelope/v1` | 18 |

Each "allowance" is one FP32 unit of the term norm, plus a small absolute term for lost subnormal intermediates.
The envelope does not assume an accumulation order, an internal width or a rounding mode inside the instruction.
A theorem about a chain of `S` instructions composes `S` envelopes into one budget.

The envelopes are premises, not axioms, and each has device evidence:

- the A100 TF32 envelope holds on 530,304 recorded outputs, and the largest error uses 32.4% of its budget;
- the Hopper `wgmma` envelope holds on 107,176,960 outputs, and the largest error uses 10.5% of its budget.

!!! warning "Subnormal operands"
    On both A100 and H100, a TF32 dot in which a subnormal operand multiplies a large partner can exceed the envelope.
    The envelopes therefore cover zero-or-normal operands only.
    Guarded kernels check for subnormal operands at run time and fall back to the exact source chain.
    Guard-free kernels take "no subnormal operand" as a caller precondition.

See [tensor cores and GEMM](../guides/tensor-cores.md) for the kernels that use these premises.

## Value premises

A guard-free fast path is correct only for inputs in a stated range.
The caller contract states that range as a **value premise**, for example "every word of A and B is finite with `|x| < 2^54`", and optionally "no word is subnormal".

- The theorem is then stated for callers that satisfy the premise.
- Inputs outside the range (overflow, infinity, NaN) have no guarantee.
- `validate-caller` checks the premise on the host for views of at most 524,288 words. For larger callers it reports `not-checked`.

Guarded kernels need no value premise.
They test their inputs in the kernel and run the exact source chain on any tile that fails the test.

## Result labels

The KernelBench results use three correctness labels.

| Label | Meaning |
| --- | --- |
| **exact** | Every output word equals the source (or PyTorch Model) word. |
| **certified to the evaluator's tolerance** | A proved bound is inside `1e-4 + 1e-4·|exact|`, the evaluator's `allclose` tolerance. |
| **certified to a proved bound (N× the tolerance)** | A proved bound exists, but it is N times the tolerance. The measured error is given beside it. |

A first-order bound that is not a Rocq theorem gives no "certified" label.

Rocq proves the symbolic bound and its premises.
Python evaluates that bound on the actual benchmark data, in FP64.
Thus the label depends on two unproved parts: a manual Python copy of the bound formula, and an FP64 reference computation.
The [trust boundary](trust-boundary.md#numerical-labels) gives the details.

!!! note "What the proofs relate"
    The proofs relate the kernel to its hand-written MLIR source.
    They do not relate that source to the original PyTorch model.
    Every KernelBench output also passes the evaluator's own `allclose` check against PyTorch on each timed input.

## Mathematical foundations

The integer and memory proofs use no axioms at all.
Numerical proofs that need real numbers use at most four standard axioms from the Rocq real-number library:

| Axiom | Meaning |
| --- | --- |
| `Classical_Prop.classic` | Excluded middle |
| `ClassicalDedekindReals.sig_not_dec` | Decide double negation or negation of a proposition |
| `ClassicalDedekindReals.sig_forall_dec` | A decidable predicate on naturals holds everywhere or has a counterexample |
| `FunctionalExtensionality.functional_extensionality_dep` | Pointwise equal functions are equal |

These axioms support the real-number construction and Flocq.
They say nothing about kernels, compilers or GPUs.
An audit checks the exact dependency set of every numerical declaration.

## Further reading

- [Math functions](../guides/math-functions.md): declared FP32 profiles and their bounds.
- [Tensor cores and GEMM](../guides/tensor-cores.md): exact and budgeted contraction kernels.
- [Trust boundary](trust-boundary.md): what is proved, checked and assumed.
- Maintainer manual: [floating-point architecture](https://github.com/ut-infraai/kcert/blob/main/docs/FLOATING_POINT_ARCHITECTURE.md), [numerical foundations](https://github.com/ut-infraai/kcert/blob/main/docs/FLOATING_FOUNDATIONS.md), [NaN contract](https://github.com/ut-infraai/kcert/blob/main/docs/FLOATING_NAN_CONTRACT.md) and [numerical budget recipes](https://github.com/ut-infraai/kcert/blob/main/docs/NUMERICAL_BUDGET_RECIPES.md).
- Envelopes: [A100 TF32 MMA](https://github.com/ut-infraai/kcert/blob/main/docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md), [A100 FP16 MMA](https://github.com/ut-infraai/kcert/blob/main/docs/A100_MMA_NUMERICAL_ENVELOPE.md), [A100 FP32-accumulator MMA](https://github.com/ut-infraai/kcert/blob/main/docs/A100_FP32_MMA_NUMERICAL_ENVELOPE_PROPOSAL.md) and [Hopper TF32 `wgmma`](https://github.com/ut-infraai/kcert/blob/main/docs/H100_WGMMA_TF32_ENVELOPE.md).
