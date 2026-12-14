# Admission and refinement

KCert gives two kinds of proof for each kernel.
*Admission* proves that the source kernel executes completely for every permitted caller.
*Refinement* proves that each transformation preserves the behavior of the program before it.
This page explains both, and how they combine into the guarantee for a final candidate.

## Why admission comes first

Consider a four-element input and this load:

```mlir
%x = memref.load %input[%i] : memref<4xi32>
```

The load is valid only when its index, address, alignment, permissions and initialized bytes are correct.
If the loop can reach index 4, some callers make the source itself fail.
A transformation proof cannot say anything useful about those callers.

Admission excludes those failures before any pass runs.
It proves safety, finite control, complete execution and memory framing under the target contract.
Admission is mandatory: the public API has no option to turn it off.
The public guarantee identifier is `total-contract-domain/v1`.

## The admission guarantee

Let `P` be the source and `C` its caller contract.
Admission proves:

```text
for every caller x:
    C(x) implies that P(x) has a complete modeled execution
```

`C(x)` includes valid argument types, views, allocation mappings and every contract clause.
The guarantee covers all permitted values and memories, not only the witness.
The witness only proves that some caller satisfies `C`.

## From contract clauses to facts

The compiler decodes the source signature and checks the contract.
It then produces typed *entry facts*.
For the increment kernel:

```text
%n      : index in [0, 4]
%input  : readable identity i32 view, capacity 4, initialized bytes [0, 16)
%output : writable identity i32 view, capacity 4
input allocation differs from output allocation
```

Each fact has a logical meaning over real runtime values and memory.
The checker proves that every permitted caller satisfies the facts.
You cannot supply a fact directly.

## How admission composes

Admission works instruction by instruction and region by region.
Every step produces a certificate, and shared theorems combine the certificates.

### Instruction certificates

An instruction certificate has three parts:

| Part | Meaning |
| --- | --- |
| Execution budget | A sufficient evaluator bound for the instruction |
| Next facts | Facts about the environment after the instruction |
| Totality proof | The instruction is defined, and the facts stay true, for every environment that satisfies the input facts |

Examples of instruction rules:

- For an index product `%row = 4 * %i`, the bounded-index rule propagates a representable interval.
- For a load, the memory rule checks the view, the index bounds, the permission, the alignment and the initialization.
- For FP32 addition, the arithmetic rule uses shared totality proofs.

No rule contains a formula for a specific kernel.

### Sequences

If instruction `I` is admitted with input facts `F` and next facts `F1`, and region `R` is admitted under `F1`, then a shared theorem admits `I; R` under `F`:

```text
instruction_admission(F, I, F1)
region_admission(F1, R)
--------------------------------
region_admission(F, I; R)
```

### Bounded loops

The loop rule checks the bounds and a positive step.
It introduces the induction variable with a checked interval and admits the body under those facts.
A loop with scalar carries must yield defined values of the declared types.

```text
checked loop bounds and step
fresh induction variable with bounded values
admitted body under the induction facts
----------------------------------------
admitted bounded serial loop
```

The loop budget is computed symbolically.
Admission does not enumerate the iterations, so it can admit large capacities.
Nested loops and consecutive loops compose recursively.

## Discover the admission rules

Each compiler build has a fixed set of proved admission rules and registered passes.
Inspect the compiler registry and stage admission metadata from a session:

```python
from kcert import Session

s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
print(s0.registry())
print(s0.stage_description(s0.stages()[0].id))
```

The rule set includes region rules, such as `region.bounded-serial` and `region.typed-serial`, and instruction rules for scalar, floating-point and memory operations.
Accepted stage descriptions and recipes keep this metadata.
A rule in the list describes the checker's scope; a particular source must still pass the checks.

## When admission rejects a kernel

A rejected source raises `Rejected` with a `.code` and a `.diagnostic`:

```python
from kcert import Rejected, Session

try:
    s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
except Rejected as error:
    print(error.code, str(error))
    print(error.diagnostic)    # includes checker diagnostic details / source path
```

The path selects an instruction by its position in nested regions.
`no-instruction-admission-rule` means that no rule proves that instruction under the available facts.
Other common diagnostics are missing parameter facts, invalid loop bounds, carried-value arity errors and yield type errors.

A rejection has one of two causes:

1. The source really fails for some permitted caller. Fix the contract or the source.
2. The checker does not yet support that construct. See [supported features and limits](../reference/support.md).

Examine the source and the contract before you decide which cause applies.

## Refinement: what a pass preserves

Each pass returns a new admitted program and a proof that it refines the program before it.
*Refinement* means that, for each permitted caller, the new program's complete observation is related to a complete observation of the earlier program.

An observation starts from the caller's arguments and memory.
It ends with the caller-visible memory after completion, including the bytes that the kernel must not change.
A pass can change scheduling, launch shape and internal representation, provided this observation is preserved.

A pass must also preserve admission.
Without that, a candidate that never completes would satisfy a result-only property trivially.

### The public guarantee

For an admitted source `P`, contract `C` and accepted candidate `Q`:

```text
for every caller x that satisfies C:
    P has a complete modeled execution
    Q has a complete modeled execution
    every permitted maximal modeled execution of Q completes
    its observation is related to a complete observation of P
```

"Every permitted maximal execution" matters for parallel code.
The guarantee holds for every thread interleaving that the model permits, not only for one schedule.

The trusted statement is in [`src/spec/contract/SourceGuarantee.v`](https://github.com/ut-infraai/kcert/blob/main/src/spec/contract/SourceGuarantee.v).
It has an exact form (`source_refines`) and a numerical form with an error budget (`source_numerical_refines`).

### Observation policies

An observation policy states which memories the guarantee compares and how.
The exact policies are:

- `exact-integer-bytes/v1` for integer sessions;
- `exact-storage-bytes/v1` for floating-point sessions, with deterministic reference arithmetic.

Numerical passes use a budgeted relation.
A tolerance does not compose for free: two passes with error `ε` each can give error `2ε`.
The policy interface therefore requires explicit composition laws.
See [numerical correctness](numerics.md).

### Composing passes

Let `P0` be the admitted source.
Each pass gives the next program and a refinement proof:

```text
immutable P0 ← P1 ← P2 ← P3
                     final candidate refines P0
```

In the quickstart, `P1` exchanges addition operands, `P2` parallelizes the loop and `P3` vectorizes it.
Composition keeps the caller signature and combines the refinements transitively.
The candidate records its generation and its relation to the original source.

### What a pass proves

A pass's proof contains its own legality conditions.
For example, `loop.parallelize` changes a one-thread launch into many threads.
It proves that:

- the generated index computations are valid;
- each source iteration has exactly one owner;
- the iterations are independent;
- the new launch has complete participants and makes progress.

`loop.vectorize` adds grouped loops, run-time alignment checks and a scalar tail.
Its proof connects each grouped step to four source iterations and preserves all other bytes.

You choose the pass name, the site and the parameters.
The pass checks them and builds the certificate.
You cannot build a candidate without its certificate.

## Where the proofs stop

Admission and refinement are statements about the model.
The native pipeline also depends on the parser, the printer, LLVM, `ptxas`, the ABI, the driver and the device.
Those links are premises, not theorems.
Build receipts bind the exact program, tools, binary, resources and launch, and native comparisons test selected callers.
The [trust boundary](trust-boundary.md) lists each premise and its evidence.

## Further reading

- [Caller contracts](contracts.md): the schema that admission starts from.
- [Pass catalogue](../reference/passes.md): each registered pass and its proof.
- [Pass pipelines](../guides/pipelines.md): composing several compiler sessions.
- Maintainer manual: [source admission](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_ADMISSION_MODEL.md) and [source refinement](https://github.com/ut-infraai/kcert/blob/main/docs/SOURCE_REFINEMENT_MODEL.md).
