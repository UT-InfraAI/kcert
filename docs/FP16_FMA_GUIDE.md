# One-round FP16 FMA

Status: implemented and validated on the integrated compiler.
The validation record binds the proof audit and fresh native checks.

The public source compiler accepts strict FP16 `math.fma`.
The modeled instruction computes the product and addition with one nearest-even FP16 rounding.
The caller supplies initialized operands, bounds, and memory permissions.
The instruction rule checks operand types and the fresh result identifier.
The shared completion theorem covers all defined FP16 bit patterns.

```mlir
%x = memref.load %left[%i] : memref<256xf16>
%y = memref.load %right[%i] : memref<256xf16>
%z = memref.load %bias[%i] : memref<256xf16>
%sum = math.fma %x, %y, %z : f16
memref.store %sum, %output[%i] : memref<256xf16>
```

The source has empty fast-math flags.
The printer recognizes exactly three FP16 operands, one FP16 result, zero regions, and an empty decoded numerical attribute core.
It retains the operand order and result identifier in this emitted operation:

```mlir
%v4 = llvm.call_intrinsic "llvm.nvvm.fma.rn.f16"(%v1, %v2, %v3)
  : (f16, f16, f16) -> f16
```

The [LLVM intrinsic specification](https://llvm.org/docs/NVPTXUsage.html#llvm-nvvm-fma-half-precision-intrinsics) describes a fused operation with precision retained through its intermediate product and addition.
The chosen intrinsic has no flush, saturation, or ReLU modifier.
The [PTX 8.3 specification](https://docs.nvidia.com/cuda/archive/12.3.0/parallel-thread-execution/index.html#half-precision-floating-point-instructions-fma) specifies nearest-even rounding and default subnormal support for `fma.rn.f16`.
The pinned MLIR 22.1.8 pipeline accepts this direct intrinsic and emits the FP16 PTX instruction.

## Why the lowering changed

The original backend route widened FP16 operands to FP32, used FP32 FMA, and then rounded to FP16.
Two rounding steps can change a result.
The saved native counterexample is:

| Value | FP16 bits |
| --- | --- |
| First operand | `0x3c01` |
| Second operand | `0x3e00` |
| Addend | `0x8001` |
| Required one-round result | `0x3e01` |
| Original widened route | `0x3e02` |

The historical request retains the original failing bytes and native PTX.
The repaired route has direct FP16 FMA and passes this counterexample.
The machine instruction definition and target capability table retain their existing definitions.

## Evidence and proof scope

[NormalizedPrinter.v](../src/emit/NormalizedPrinter.v) contains six new closed declarations.
They connect the shape checker to the exact decoded `FloatFMA Binary16 NearestEven` operation and the intrinsic emission template.
[FloatingArithmeticTotality.v](../src/spec/ir/FloatingArithmeticTotality.v) reuses the existing all-format completion theorem.
The change adds no global axiom or mathematical foundation.

The archived investigation tested 1,697 raw-pattern triples against the actual Rocq definition.
The widened route failed 18 cases; the direct intrinsic passed every case.
The formal source regression has 18 examples.
Public tests cover admission, empty flags, refusal of relaxed flags, complete model observations, mapping, native syntax verification, and fresh replay.
The fresh native record contains ten passing serial and mapped cases at counts 0, 1, 5, 16, and 256.
It compares every initialized allocation, inactive output byte, and guard byte.
Permitted arithmetic NaNs use the existing result relation.

The existing external compiler and target-conformance premises cover backend translation and hardware execution.
The emission proofs establish the selected modeled operation and emitted template.
Finite A100 diagnostics provide evidence for the backend route.

## Reproduction

```sh
make fp16-fma-regression
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 test/differential/fp16_fma_source_conformance.py
```

The native command requires the pinned compiler and an available A100.
The runner builds from the public compiler, verifies receipts, checks direct FP16 PTX, and compares complete observations.
The [public tests](../test/compiler/test_fp16_fma_source_api.py) contain a complete source, caller contract, and witness.
FP16 accumulation transformations must also prove their source-bound numerical error and complete fallback.
