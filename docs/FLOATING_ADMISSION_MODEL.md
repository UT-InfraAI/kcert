# Scalar floating-point admission and A100 capabilities

Date: 2026-10-05.
Use the [style guide](DOCUMENTATION_STYLE.md) for prose and technical terms.
This checkpoint connects the shared floating-point operations to normalized declarations and target checks.
The [execution baseline](FLOATING_EXECUTION_MODEL.md) completes numerical execution and conditional acceptance for the initial scalar model.

## Portable capability contract

[The portable contract](../src/spec/target/Floating.v) gives supported formats, arithmetic modes, narrowing modes, integer conversion modes, and integer widths.
Legality proofs can use these conditions as premises.
A different GPU can supply different capability data through the same interface.

`floating_instruction_refinement` is an explicit premise over an independent native instruction relation.
For an admitted operation with checked operands and a defined reference result, it requires the native result to satisfy `floating_operation_outcome`.
It does not follow from a capability flag or a GPU name.
The [NaN relation](FLOATING_NAN_CONTRACT.md) permits arithmetic NaN encodings and requires exact non-NaN results.
Transport operations preserve actual bits.

Definedness is necessary for floating-point to integer conversion.
The selected MLIR semantics produces poison for NaNs, infinities, and out-of-range results.
PTX conversion can return zero or a saturated integer in these cases.
A kernel proof must establish defined conversions when their results reach observable storage or control.
The instruction premise does not equate these different invalid outcomes.

## A100 instance

[The A100 data](../src/spec/profiles/a100_v0/Floating.v) supplies these conditions:

| Operation class | Admitted behavior |
| --- | --- |
| Formats | Scalar FP16 and FP32 |
| FP16 add, multiply, FMA | Nearest-even rounding |
| FP32 add, multiply, FMA | Nearest-even, toward zero, toward negative infinity, toward positive infinity |
| FP32 to FP16 | The four target rounding modes |
| Integer to floating-point | The four target rounding modes; widths 8, 16, 32, and 64 |
| Floating-point to integer | Truncation toward zero; widths 8, 16, 32, and 64; definedness conditions |
| Underflow | Gradual underflow in the strict reference; native conformance must preserve it |
| Arithmetic NaNs | The documented permitted-result relation |
| Loads, stores, constants, select | Exact transport of the actual representation |

The instance excludes nearest-away rounding and i1 numerical conversion.
A conversion width does not imply a single native PTX instruction.
The compiler refinement premise must cover its actual lowering.

The selected behavior comes from the pinned [PTX 8.3 specification](https://docs.nvidia.com/cuda/archive/12.3.2/parallel-thread-execution/index.html).
The strict baseline excludes flush-to-zero modes, approximate operations, saturation flags, and implicit contraction.
It does not contain BF16, packed vectors, tensor instructions, or warp collectives.

## Target identity and program checks

[The composition root](../src/spec/profiles/a100_v0/Baseline.v) defines `a100_floating_default_target`.
Its identities are `gpu-core-scalar-fp/v1` and `a100-core-scalar-fp/v1`.
The recipe is `nvptx64-static-scalar-fp-llvm22.1.8/v1`.
The launch, memory, visibility, barrier, and resource contracts use the existing A100 instances.
The integer target retains `gpu-core-int/v1` and has no floating-point capability.

`check_target_program` checks the selected fragment, caller types, scratch formats, carried types, and nested floating-point operations.
Both normalized initialization and direct target invocation use this check.
An unused floating-point parameter or scratch declaration cannot enter the integer target.
Resource receipts remain bound to the full target identity and binary identity.
The recipe label does not prove that an external compiler implements the declared numerical behavior.

## Normalized MLIR operations

[The floating-point schemas](../src/spec/ir/NormalizedFloating.v) retain formats, raw literal bits, predicates, rounding, and fast-math attributes.
[The shared primitive decoder](../src/spec/ir/NormalizedPrimitive.v) checks their annotated inputs and outputs against shared static typing.
Its table now contains 46 primitive names.
Constants and select retain their existing names for both integer and floating-point types.
The extended fragment has 55 selected names with structured operations and declarations.

| Names | Selected semantics |
| --- | --- |
| `arith.constant` | Valid raw FP16 or FP32 bits with the declared format |
| `arith.addf`, `arith.mulf` | Nearest-even arithmetic |
| `arith.divf` | Strict FP32 division with one nearest-even rounding step |
| `arith.subf` | Strict FP32 subtraction `x + (-y)` with one nearest-even rounding step ([guide](FP32_SUBTRACT_GUIDE.md)) |
| `math.fma` | Multiplication and addition with one final nearest-even rounding step |
| `math.sqrt` | Strict FP32 square root with one nearest-even rounding step |
| `arith.cmpf` | All 16 ordered and unordered predicates |
| `arith.extf` | FP16 to FP32 |
| `arith.truncf` | FP32 to FP16; absent rounding means nearest-even |
| `arith.sitofp`, `arith.uitofp` | Signed or unsigned integer conversion with nearest-even rounding |
| `arith.fptosi`, `arith.fptoui` | Signed or unsigned conversion with truncation toward zero and poison rules |
| `arith.select` | Exact selected binding; the unselected poison operand does not affect the result |
| `memref.load`, `memref.store`, `memref.dim`, `memref.cast`, `memref.subview` | Shared memory instructions with retained floating-point interpretation |

The pinned [MLIR arithmetic specification](https://mlir.llvm.org/docs/Dialects/ArithOps/) and [math specification](https://mlir.llvm.org/docs/Dialects/MathOps/#mathfma-mathfmaop) supply operation meanings.
External parsing and normalization must retain these data faithfully.
The baseline accepts absent or empty fast-math flags where the selected operation supports that attribute.
It rejects every nonempty flag, duplicate key, unknown key, wrong annotation, and unsupported format.
The reference decoder can retain nearest-away narrowing, but the A100 program check rejects that mode.

## Scratch interpretation

Normalized workgroup and private declarations retain an optional floating-point format.
Integer declarations use no format.
The physical reservation, byte size, owner domain, bounds, and retirement rules use the existing scratch model.
Binding a floating-point attribution gives `FloatingMemrefBinding` with the exact declared format.
The attribution checker also checks that its format agrees with its storage width.
Casts and subviews preserve interpretation through the shared type checker.

## Execution and remaining integration

The reference executor selects one arithmetic result.
The [numerical execution relation](FLOATING_EXECUTION_MODEL.md) adds permitted arithmetic outcomes over the shared collective state.
Typed observations, universal FMA source families, actual byte-trace admission, and conditional native acceptance complete the initial scalar model.
Source proofs must justify numerical observations in the presence of aliased descriptors.
An integer alias that reads a NaN payload cannot use a numerical equivalence without further proof.
The public sealed optimization registry remains integer-only.
