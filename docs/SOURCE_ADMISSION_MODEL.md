# Source admission: establish complete modeled execution

Source admission establishes that every caller permitted by a contract has a complete modeled source execution.
The public compiler uses guarantee `total-contract-domain/v1`.
Admission is mandatory in this workflow.

This chapter explains the certificate, its construction, and its extension points.
The [nested-loop tutorial](NESTED_LOOP_GUIDE.md) gives a concrete recursive example.
The [refinement chapter](SOURCE_REFINEMENT_MODEL.md) explains how passes consume admitted stages.

## Why source validity matters

Consider a four-element input and this source load:

```mlir
%x = memref.load %input[%i] : memref<4xi32>
```

The operation is valid only when its index, address, alignment, permissions, and initialized bytes satisfy the selected semantics.
If the enclosing loop permits index four, the source has an invalid caller case.
A transformation theorem with source-validity premises cannot establish behavior for that case.

Total admission checks that the contract excludes such failures throughout source execution.
Its conclusion includes safety, finite control, complete execution, and memory framing under the target contract.
This gives every accepted kernel package a common starting guarantee.

## The quantified guarantee

Let `P` be the immutable source and `C` its caller contract.
The admission guarantee has this explanatory form:

```text
for every caller x:
    C(x) implies complete modeled execution of P(x)
```

`C(x)` includes valid argument types, descriptors, allocation mappings, and declared caller requirements.
Target laws remain premises of the execution model.
The guarantee covers all permitted values and memories, including callers different from the witness.

The witness proves that some `x` satisfies `C(x)`.
Universal execution follows from shared checker soundness.
A concrete execution probe tests one caller and returns observations for that caller.

## From caller clauses to source facts

The source decoder establishes the exact parameter signature.
Contract checking establishes bounds, permissions, alignment, initialized regions, and separation conditions.
The fact generator turns these results into typed entry facts.

For the increment tutorial:

```text
%n      : index in [0, 4]
%input  : readable identity i32 view, capacity 4, initialized bytes [0, 16)
%output : writable identity i32 view, capacity 4
input allocation differs from output allocation
```

A fact has a logical interpretation over actual runtime values and memory.
The checker proves that every permitted caller environment satisfies the generated facts.
The caller cannot supply an unchecked fact that replaces this interpretation.

The [input-contract chapter](INPUT_CONTRACT_MODEL.md) explains the data schema.
[SourceAdmission.v](../src/analyses/admission/SourceAdmission.v) connects generated facts to source execution.

## Instruction certificates

An instruction certificate has three main components:

| Component | Meaning |
| --- | --- |
| Execution budget | A sufficient evaluator bound for that instruction |
| Next facts | Facts describing its resulting environment |
| Totality proof | Defined execution and preserved fact interpretation for every environment satisfying the input facts |

The certificate also preserves initialized-memory validity relative to the initial memory.
Stores can change byte values while preserving this validity.
A separate refinement relation controls which observable byte values a transformation may change.

For an index multiplication `%row = 4 * %i`, the bounded-index rule propagates a representable interval.
For a load, the primitive rule checks the view, index bounds, permission, alignment, and initialization evidence.
For FP32 addition, the primitive rule uses shared arithmetic totality.

The implemented record is [instruction_admission](../src/analyses/admission/AdmissionCertificate.v).
Its theorem quantifies over runtime environments, memories, contexts, and sufficient fuel.
The interface has no kernel-specific result formula.

## Region certificates

A region certificate states total execution for an exact region, entry facts, and expected terminator kind.
The top-level `region_admission` interface returns an empty result list and a final memory.
A shared `value_region_admission` certificate also describes typed values yielded by nested regions.
A proved adapter connects an empty value-region result to the top-level interface.
The [typed-loop guide](TYPED_LOOP_GUIDE.md) gives accumulator examples and the complete construction.
The [scoped-fold guide](SCOPED_FOLD_ADMISSION.md) extends these certificates to generated GPU indices and residual typed loop frames.
The [access guide](STRUCTURED_FOLD_ACCESS.md) adds nested caller provenance, checked separation, and affine output-address evidence.
The public output-fold mapping pass still needs owner evidence through fold boundaries, collective independence, and source refinement.

The following is explanatory Rocq pseudocode:

```coq
(* Pseudocode; see AdmissionCertificate.v for all dependent parameters. *)
Record region_admission facts region := {
  budget : N;
  total : forall environment memory fuel,
    environment_models facts environment ->
    initialized_memory_is_valid memory ->
    sufficient_fuel budget fuel ->
    exists final,
      evaluate region environment memory fuel = Returned ([], final) /\
      initialized_memory_is_valid final
}.
```

The actual record additionally binds index width, expected exit, machine configuration, execution context, and base memory.
These parameters make the certificate reusable across supported sources and target instances.

## Sequence composition

Suppose the checker admits instruction `I` with input facts `F` and next facts `F1`.
Suppose it admits the following region `R` under `F1`.
The shared sequence theorem constructs admission for `I; R` under `F`.

```text
instruction_admission(F, I, F1)
region_admission(F1, R)
--------------------------------
region_admission(F, I; R)
```

The sequence proof connects the instruction's actual resulting environment to the following region's entry condition.
It also combines their evaluator bounds according to the evaluator's fuel structure.
[admit_sequence](../src/analyses/admission/AdmissionCertificate.v) implements this construction.
The compiler visits each source instruction and composes certificates recursively.

## Bounded loop composition

The loop rule checks bounds and a positive step.
It introduces a fresh induction identifier with a checked interval.
It recursively admits the body under those local facts.
An empty-result loop terminates with an empty yield.
A loop with scalar carries yields defined values of the declared carried types.

```text
checked loop geometry
fresh induction variable with bounded values
admitted body under the induction facts
----------------------------------------
admitted bounded serial loop
```

The rule proves that each required body execution is defined and preserves initialized-memory validity.
It then proves finite loop execution from the checked geometry and body certificate.
Parent facts remain available after the loop.
Body-local SSA identifiers remain inside their scope.

[LoopComposition.v](../src/analyses/execution/LoopComposition.v) implements the empty-result rule.
[ValueRegionAdmission.v](../src/analyses/admission/ValueRegionAdmission.v) supplies typed yields, carried values, result bindings, and an empty-range constructor.
[AdmissionRegistry.v](../src/analyses/admission/AdmissionRegistry.v) applies it recursively to nested regions and consecutive loops.
Finite AST nesting is supported within parser and wire limits.

The loop checker computes binary execution budgets symbolically.
Admission derives universal iteration validity from symbolic bounds and body certificates.
Concrete source and candidate probes still execute iterations and can reach their evaluator limits.

## Discover capabilities and use rejection paths

Inspect the compiler registry and stage admission metadata through `kcert.Session`:

```python
from kcert import Session

s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
print(s0.registry())
print(s0.stage_description(s0.stages()[0].id))
```

The current build exposes these version-one rules:

| Name | Role |
| --- | --- |
| `region.typed-serial` | Compose bounded serial loops with defined scalar carries and typed yields |
| `region.bounded-serial` | Compose sequences and nested bounded loops with empty yields |
| `instruction.total` | Admit checked scalar, FP32, and initialized rank-one memory operations |
| `index.bounded` | Propagate representable bounds through selected index arithmetic, positive constant quotients, and bounded remainders |
| `integer.constant-shift` | Prove defined integer shifts from a source constant below the bit width |

Accepted stage descriptions and recipes retain this metadata.
The compiler build identity binds the implemented rules.
Capability discovery describes registered checker scope; a particular source must still satisfy the checks.

An intake rejection raises `Rejected` with a `.code` and `.diagnostic`:

```python
from kcert import Rejected, Session

try:
    s0 = Session(source, contract, witness=witness, target="a100@v0", device="docs-a100-test")
except Rejected as error:
    print(error.code, str(error))
    print(error.diagnostic)
```

This excerpt uses `Session`, source bytes, contract, and witness from the tutorial.
For the widened nested example, the path `[4, 1, 1]` selects the inner load.
`no-instruction-admission-rule` reports a missing certificate for that instruction under its available facts.

Common diagnostics include missing parameter facts, invalid loop geometry, carried argument or result arity, fresh-binding failures, and yield type errors.
The compiler proves agreement between execution-check rejection and diagnostic reporting.
A rejection can identify a real invalid case or an incomplete checker capability.
Inspect the source and contract before classifying the reason.

## Extend admission

Instruction extensions implement a data checker and its semantic soundness theorem.
Their common result is an instruction certificate with next facts.
Region extensions return the same region certificate interface used by the current bounded-loop engine.

The build-time registry composes proved implementations.
Adding a rule requires source changes, proof checking, extraction, and public validation.
Runtime request data selects from the built capabilities.
The [extension guide](project/contributing.md) gives the development sequence and file locations.

Useful future extensions include interval and view invariants for carries, branch joins, and initialization established by earlier stores.
Each extension must establish the existing total execution conclusion for its accepted fragment.
The [roadmap](COMPILER_REFERENCE.md) assigns completion criteria to these extensions.

## Total and conditional modes

Total admission requires complete source execution throughout the declared caller domain.
This is the current public guarantee.
The API has no option to disable admission or select conditional refinement.

A future conditional mode could restrict guarantees to the immutable source's defined input domain.
It would still need candidate completion and observation preservation on that domain.
Its source-validity and composition interfaces require separate proofs.
A different guarantee identifier would expose that distinction to callers and replay records.

Read the [compiler contract](COMPILER_CONTRACT.md) for the public obligation boundary.

## Example: a source-derived shift premise

```mlir
%amount = arith.constant 4 : i32
%decoded = arith.shrui %packed, %amount : i32
%mask = arith.constant 15 : i32
%nibble = arith.andi %decoded, %mask : i32
```

Admission binds `%amount` to `AdmissionIntegerConstant W32 4`.
The shift rule checks that four is below 32 and that `%packed` has a defined `i32` value.
Its completion theorem covers every 32-bit value of `%packed`, including values with the top bit set.
The result has fact `AdmissionScalar (Integer W32)`.
The ordinary bitwise rule then admits the mask operation.
The caller supplies input initialization and access conditions through its contract.
The source supplies the constant shift amount.

The same rule admits sign-bit extraction with an arithmetic shift by 31.
A shift by 32 rejects total admission because its result is poison.
An amount loaded from memory also needs further bound evidence before this rule can admit it.
See the [shared source tests](../test/compiler/test_shift_source_api.py) for complete programs and replay examples.
