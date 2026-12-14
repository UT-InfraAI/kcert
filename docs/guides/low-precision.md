# Low precision: FP16 and INT4

This guide explains how KCert handles FP16 storage and arithmetic, conversions between FP16 and FP32, packed FP16 instructions, and INT4 dequantization.
You will learn which operations are admitted, how native results are compared, and which passes produce packed code.

The examples come from quantized-inference kernels such as AWQ and GPTQ dequantization and GEMV.

## FP16 storage and arithmetic

An FP16 value occupies two bytes, stored little-endian.
Loads and stores keep the exact bits, including signed zeros, subnormals and NaN payloads.

```mlir
%x = memref.load %left[%i] : memref<16xf16>
%y = memref.load %right[%i] : memref<16xf16>
%value = arith.mulf %x, %y : f16
memref.store %value, %out[%i] : memref<16xf16>
```

| Operation | Support |
| --- | --- |
| `arith.addf`, `arith.mulf` on `f16` | Nearest-even rounding, empty fast-math flags |
| Comparison and `arith.select` | Ordered less-or-equal comparison |
| Integer conversion (`arith.sitofp`, `arith.uitofp`) | Keeps the declared width and signedness |
| `math.fma` on `f16` | One rounding, with a direct native intrinsic (below) |
| `arith.extf`, `arith.truncf` | FP16 to FP32 and FP32 to FP16 (below) |
| FP16 scalar loop carries | Admitted; native arithmetic observation is not supported yet |

The reference semantics define every result, including zeros, subnormals, infinities, overflow and NaNs.
`loop.parallelize/v1` accepts direct-index FP16 pointwise bodies.

### Native comparison

Transport and integer conversion compare exact bytes.
Flat FP16 arithmetic uses a descriptor that the compiler derives from the source:

```json
{
  "schema": "arithmetic-nan-outputs/v3",
  "format": "f16",
  "count_argument": 3,
  "elements_per_count": 1,
  "output_arguments": [2]
}
```

In an active arithmetic output cell, a modeled NaN can match any permitted native NaN encoding.
Every other byte stays exact: non-NaN results, zero signs, inputs, inactive outputs, guards and other allocations.
The native runner refuses a source whose descriptor it does not support.

## One-rounding FP16 FMA

Strict FP16 `math.fma` computes the product and the addition with one nearest-even rounding.
The printer emits it as a direct intrinsic:

```mlir
%v4 = llvm.call_intrinsic "llvm.nvvm.fma.rn.f16"(%v1, %v2, %v3)
  : (f16, f16, f16) -> f16
```

!!! warning "Why the direct intrinsic matters"
    A route that widens to FP32, uses FP32 FMA and rounds back to FP16 rounds twice.
    For operands `0x3c01`, `0x3e00` and addend `0x8001`, the one-rounding result is `0x3e01`.
    The widened route gives `0x3e02`.
    KCert uses the direct `fma.rn.f16` instruction, which has no flush, saturation or ReLU modifier.

## Mixed precision

`floating.format-conversion/v1` admits `arith.extf` (FP16 to FP32) and `arith.truncf` (FP32 to FP16).
Extension is exact for every finite FP16 value.
Truncation uses nearest-even rounding and can produce a subnormal or an infinity.

```mlir
%half = memref.load %input[%i] : memref<16xf16>
%single = arith.extf %half : f16 to f32
%product = arith.mulf %single, %single : f32
%result = arith.truncf %product : f32 to f16
memref.store %result, %output[%i] : memref<16xf16>
```

### Bounded variable shifts

A shift amount must be less than the bit width.
A sample caller cannot prove that for all callers, so the compiler derives the interval from the source:

```mlir
%lane = arith.remui %column, %eight : index
%parity = arith.remui %lane, %two : index
%half_lane = arith.divui %lane, %two : index
%high = arith.muli %parity, %sixteen : index
%low = arith.muli %half_lane, %four : index
%offset = arith.addi %high, %low : index
%amount = arith.index_castui %offset : index to i32
%decoded = arith.shrui %packed, %amount : i32
```

Here the source bounds give `0 <= offset < 29`, so the shift is defined.

### Ordered FP32 folds with FP16 outputs

An FP32 accumulation can run in source order and store an FP16 result:

```mlir
%sum = scf.for %k = %zero to %rows step %one
    iter_args(%acc = %initial) -> (f32) {
  %term = arith.mulf %x, %weight : f32
  %next = arith.addf %acc, %term : f32
  scf.yield %next : f32
}
%result = arith.truncf %sum : f32 to f16
memref.store %result, %output[%output_index] : memref<16xf16>
```

The observation checker accepts a positive-zero initial value, a readonly straight fold body and one store per output at the checked row-major position.
Mapping passes keep the exact accumulation order.

## Packed FP16

### Eight-lane packet transport

`memory.fp16.pack` groups eight adjacent FP16 loads or stores into one sixteen-byte packet:

```python
compiler.apply(compiler.propose("memory.fp16.pack", [0], integers=[8]))
compiler.apply(compiler.propose("memory.fp16.pack", [22], integers=[8]))
```

The packet keeps the bits of each lane.
The pass keeps the source instruction order and adds no scalar work.
Shared store, load and batch scheduling passes put scattered accesses into the canonical adjacent form first.

### Two-lane arithmetic

`floating.pack_half2` groups two independent strict FP16 operations into one `add.rn.f16x2` or `mul.rn.f16x2` instruction:

```mlir
%low = arith.mulf %x0, %y0 : f16
%high = arith.mulf %x1, %y1 : f16
```

The pass checks the operation names, types, empty fast-math flags, and that the second operation does not depend on the first.
The proof uses the two scalar operations as the reference.

## INT4 dequantization

### Paired decode

`integer.pack_int4_decode/v1` decodes two signed INT4 differences from packed 32-bit words in one packed FP16 sequence.
Before native emission, it checks these conditions:

- two adjacent conversions load their weight from the same address, and their zero point from the same address;
- within each lane, the weight and zero-point shifts agree;
- the first shift is in `[0, 16)`, and the second shift is the first plus 16.

The pass adds no target or numerical premise.

### Exact FMA after a decode

`integer.pack_int4_fp32` decodes INT4 codes to FP32.
When a following FP32 multiply and add has the form `scale * code + addend`, native emission can use one FMA.

This is exact because an FP16 value times an integer from 0 to 15 is exactly representable in FP32.
The compiler checks, from the source, that `scale` comes from an FP16 extension and that `code` comes from a checked raw INT4 decoder.
In other cases, it keeps the separate multiply and add.

!!! example "A refused fusion"
    With an FP32-derived `scale = 1 + 2^-23`, `code = 3` and `addend = -3`, the separate operations give `2^-21`.
    An FMA would give `3 * 2^-23`.
    The compiler refuses fusion for this factor.

## Further reading

- [Numerical correctness](../concepts/numerics.md): exact, certified and budgeted results.
- [Math functions](math-functions.md): declared FP32 functions.
- Maintainer guides:
  [FP16](https://github.com/ut-infraai/kcert/blob/main/docs/FP16_PUBLIC_GUIDE.md),
  [FP16 FMA](https://github.com/ut-infraai/kcert/blob/main/docs/FP16_FMA_GUIDE.md),
  [FP16 packets](https://github.com/ut-infraai/kcert/blob/main/docs/FP16_PACKET_TRANSPORT.md),
  [packed FP16 arithmetic](https://github.com/ut-infraai/kcert/blob/main/docs/PACKED_ARITHMETIC_INTEGRATION.md),
  [mixed precision](https://github.com/ut-infraai/kcert/blob/main/docs/MIXED_PRECISION_FOLDS.md),
  [paired INT4 decode](https://github.com/ut-infraai/kcert/blob/main/docs/PAIRED_INT4_DECODE.md) and
  [exact INT4 FMA](https://github.com/ut-infraai/kcert/blob/main/docs/EXACT_INT4_FMA.md).
- The [AWQ GEMV package](https://github.com/ut-infraai/kcert/tree/main/bench/quant/awq_gemv) combines these capabilities.
