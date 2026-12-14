# Tensor cores and GEMM

This guide describes the verified contraction kernels: matrix multiplication (GEMM) and convolution.
You will learn the difference between the exact CUDA-core kernels and the tensor-core kernels, how to request each one, and what each proof states.

## Overview

A contraction pass recognizes a source that has a fixed form, maps it exactly, and lets native emission select a fast kernel for it.
Each kernel has its own **tile machine**, a Rocq model of the kernel at the level of tiles and thread publications.
A refinement theorem relates every run of the tile machine to the source.

| Pass | Hardware | Source | Result |
| --- | --- | --- | --- |
| `contraction.ordered_fp32_tiles` | CUDA cores | Ordered FP32 GEMM | Exact |
| `contraction.ordered_fp32_conv` | CUDA cores | Strict FP32 2D/3D convolution | Exact |
| `contraction.tf32_mma` | A100 `mma.sync` TF32 | Conv1d or 2D/3D convolution with TF32-rounded operands | Output budget |
| `contraction.tf32_mma_gemm` | A100 `mma.sync` TF32 | GEMM with TF32-rounded operands | Output budget |
| `contraction.split_tf32_mma` | A100 `mma.sync` TF32 | Split-operand ("3xTF32") GEMM | Output budget |
| `contraction.tf32_wgmma` | Hopper `wgmma` TF32 | TF32 GEMM and convolution | Output budget |

Other contraction passes cover epilogues, a balanced last wave, Winograd convolution and transposed convolution by output phases.
The [pass catalogue](../reference/passes.md) lists all of them.

## Exact kernels on CUDA cores

### Ordered FP32 tiled GEMM

`contraction.ordered_fp32_tiles` maps an ordered FP32 GEMM source exactly.
Native emission then selects a shared-memory and register-tiled kernel.
The kernel is proved to publish **the source's own word** at every active output.

```python
c = Compiler(source, contract, witness, device=device)
c.apply(c.propose('contraction.ordered_fp32_tiles', [], integers=[BM, BN, BK, WM, WN, LM, blocks]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

The source is a triple loop over rows, columns and `k`, with an FMA body or a strict multiply/add body:

```mlir
%dot = scf.for %k = %zero to %kact step %one iter_args(%acc = %zero_f32) -> (f32) {
  ...
  %next = math.fma %av, %bv, %acc : f32
  // or: %p = arith.mulf %av, %bv; %next = arith.addf %acc, %p
  scf.yield %next : f32 }
```

The strict multiply/add body is never fused into an FMA.
The template also accepts transposed A, transposed B, batched A and B (including split-K slices), and a `triu`/`tril` mask on the store.

The integers select the block tile (`BM`, `BN`), the K window (`BK`), the warp tile (`WM`, `WN`), the lane layout (`LM`) and an occupancy hint (`blocks`).
For example, `[48, 64, 8, 48, 64, 4, 8]` gives one warp per 48×64 tile with 12×8 outputs per thread.

**What is proved.** For every caller that the contract accepts:

- the source writes the ordered chain at every active output;
- the tile machine has a finished run;
- every maximal run publishes each active output's source word exactly once, and nothing else.

There is no device or numerical premise, because every step is the source's own FP32 operation.
The kernel's K windows consume positions `0 .. kact-1` in order, so the register chain is the source chain.

Variants:

- `contraction.ordered_fp32_tiles_balanced` splits the last rows into smaller tiles, so the final wave of blocks is better balanced. Every output keeps its chain.
- `contraction.ordered_fp32_tiles_epilogue` adds a straight-line strict-FP32 epilogue (bias, activation, scaling, residual loads) before the store.
- Request strings `["cp-async"]`, `["cp-async", "2"]`, and `["cp-async", "3"]` are refused with a `retired-schedule` reason; omit them to use the proved register-staged stage-0 kernel.

### Ordered FP32 convolution

`contraction.ordered_fp32_conv` maps a strict FP32 2D or 3D convolution as an implicit GEMM.
The weight is the A operand and the input window ("im2col") is the B operand.
The kernel reuses the GEMM kernel's staging and pipeline, and it is also proved exact.

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='exact')
c.apply(c.propose('contraction.ordered_fp32_conv', [], integers=[BM, BN, BK, WM, WN, LM, blocks]))
```

The base form has unit stride and dilation, no padding and no bias.
`contraction.ordered_fp32_conv_epilogue` adds checked tails such as a channel bias and an activation.

## TF32 tensor cores

### Why TF32

With default settings, PyTorch lets cuDNN run FP32 convolutions on TF32 tensor cores (`torch.backends.cudnn.allow_tf32` is true).
Strict FP32 results can then differ from the PyTorch reference by more than a `1e-4` tolerance.
A source that rounds both operands to TF32 and accumulates in FP32 matches that reference behavior.
KCert makes this rounding explicit in the source.

### The declared rounding `tf32-rna/v1`

`tf32-rna/v1` maps an FP32 word to a TF32 word, which is an FP32 word whose 13 low fraction bits are zero:

| Input | Result |
| --- | --- |
| Not NaN | `(w + 0x1000) & 0xffffe000` (nearest, ties away from zero) |
| NaN | `0x7fc00000` |

The source writes it with integer operations, so the rounding needs no device premise:

```mlir
%wb = arith.bitcast %w : f32 to i32
%wm = arith.andi %wb, %magnitude : i32        // 0x7fffffff
%wn = arith.cmpi ugt, %wm, %infinity : i32    // 0x7f800000
%wa = arith.addi %wb, %half : i32             // 0x1000
%wk = arith.andi %wa, %keep : i32             // 0xffffe000
%ws = arith.select %wn, %canonical, %wk : i32 // 0x7fc00000
%wr = arith.bitcast %ws : i32 to f32
```

KCert kernels use these integer operations, not `cvt.rna.tf32.f32`.
That instruction agrees on every non-NaN word, but it can turn some NaNs into infinities.

### Requesting a TF32 kernel

Open the session with the TF32 numerical policy, then apply the pass:

```python
c = Compiler(source, contract, witness, device=device, numerical_policy='a100-tf32-mma/v1')
c.apply(c.propose('contraction.tf32_mma', [], integers=[grid]))
mlir, replay = c.artifact(argument_metadata='contract-facts')
```

The pass itself is exact: it maps the source with the proved output-fold mapping.
The policy only allows native emission to select the tensor-core kernel.
In a strict session the same pass keeps the scalar kernel.

The single-pass GEMM uses `contraction.tf32_mma_gemm [grid]`, with an A100 kernel that has 128×128 tiles, a four-stage `cp.async` pipeline and swizzled `ldmatrix` fragments.
On a 4096³ GEMM it reaches 0.87–0.91× of cuBLAS TF32 with the same error against FP64.
`contraction.tf32_mma_gemm_epilogue` fuses a straight-line FP32 epilogue.

### What is proved

For every caller that the contract accepts:

- the source writes the declared sequential TF32 chain at every output;
- the tile machine has a finished run, and every maximal run publishes exactly one word per output;
- every published word is within the **output budget** of its source word.

The budget adds two bounds against the same exact sum of TF32 products:

```text
budget = source chain bound (TERMS terms) + native chain bound (10 allowances per instruction)
```

The native chain bound comes from the [device envelope](../concepts/numerics.md#device-envelopes-for-tensor-cores) for `mma.sync.aligned.m16n8k8.row.col.f32.tf32.tf32.f32`.
That envelope, and the claim that the instruction responds, are hypotheses of the theorem.

### Guarded and guard-free kernels

A TF32 kernel must keep every instruction inside the envelope's guard.
KCert offers two ways to do this.

**Guarded kernels** test their inputs in the kernel.
A block vote checks each raw word against a magnitude limit (`|rna w| < 2^56`) and, since the subnormal exclusion, for subnormal operands.
A tile that fails the test runs the **exact scalar source chain** instead.
These kernels need nothing from the caller.

**Guard-free kernels** have no test and no fallback.
They need a [value premise](../concepts/numerics.md#value-premises) in the caller contract:

- every word of A and B is finite with `|x| < 2^54` (GEMM) or `2^56` (convolution);
- no operand word is subnormal;
- at most 65,536 K positions per GEMM chain.

With these premises, every instruction input is inside the envelope's guard, so the same budget holds.
The compiler selects a guard-free kernel only when the contract's premises cover both operands.
Inputs outside the range have no guarantee.

!!! note "Why K is limited"
    The budget grows like `exp(1.25 K / 2^23)` relative to the term norm.
    At 65,536 terms with `|x| < 2^54`, both the source and native running bounds stay inside the FP32 range.
    A 32-bit K is out of reach of these proofs for any input bound.

### Split-TF32 ("3xTF32")

`contraction.split_tf32_mma` uses three TF32 products per step to recover close to FP32 accuracy:

```text
ah = rna(a)   al = rna(a - ah)   bh = rna(b)   bl = rna(b - bh)
acc = fma(al, bh, acc); acc = fma(ah, bl, acc); acc = fma(ah, bh, acc)
```

The source is exact FP32, and every session can execute it as written.
In a TF32 session, native emission selects a tensor-core kernel with three `mma.sync` per K step.
Its budget is the source chain bound plus the MMA envelope over `3·ceil(K/8)` instructions.
The kernel is guarded and falls back to the exact source chain on any failing tile.

## Hopper `wgmma`

On the `h100@v0` target profile, `contraction.tf32_wgmma` prints kernels for `sm_90a` with `wgmma.mma_async.sync.aligned.m64nNk8.f32.tf32.tf32`.
A warpgroup of 128 threads computes a 64×N tile from operands in shared memory.

The pass takes request strings for its variants, for example:

| Request | Kernel |
| --- | --- |
| (none) | Operands staged with plain loads and shared-memory stores |
| `["tma"]` | Operands staged with TMA bulk tensor copies and an mbarrier |
| `["split"]` | Split-TF32 body with accumulator promotion |
| `["wide"]`, `["wide-split"]` | 384 threads: a TMA producer warpgroup and two consumer warpgroups |
| `["presplit"]` | Reads operands that an earlier exact stage split into hi and lo planes |
| `["conv-premised"]` | Guard-free im2col convolution under value premises |

**What is proved.** The `wgmma` tile machine models the instruction's register layout, its shared-memory descriptors and the 128-byte swizzle.
Proofs show that the descriptors are valid, that distinct operand elements have distinct addresses, and that each output has exactly one owner thread.
The output theorem bounds each published word against the source chain, under the `wgmma` envelope premise.

The envelope uses 20 allowances per instruction.
It is derived from the PTX ISA wording, not from measurements.
On an H100, 107,176,960 measured outputs satisfy it, and the largest error uses 10.5% of the budget.

!!! warning "Trusted printer details"
    The `wgmma` tile machine does not model how the shared-memory images are written.
    TMA copies, mbarrier phases, `wgmma.fence`, `commit_group` and `wait_group` placement, the async proxy and register reallocation are trusted printer details.
    CPU checks compare the printed descriptor constants and addresses with the Rocq plan and with CuTe.
    See the [trust boundary](../concepts/trust-boundary.md#the-machine-models).

## What the tile machines do not cover

All contraction tile machines omit shared-memory staging, barriers, asynchronous copies and warp votes.
The claim that the printed kernel implements its tile machine is part of the trusted printer boundary.
Native checks support that claim: each package compares every output, inactive word and guard byte against an independent oracle, over several geometries, value families (including ties, subnormals and unguarded tiles) and pointer alignments.

## Further reading

- [Numerical correctness](../concepts/numerics.md): budgets, envelopes and value premises.
- [Targets](targets.md): the `a100@v0` and `h100@v0` profiles.
- [Pass catalogue](../reference/passes.md): every registered contraction pass.
- Maintainer manual: [ordered tiled GEMM](https://github.com/ut-infraai/kcert/blob/main/docs/ORDERED_TILE_GEMM.md), [ordered convolution](https://github.com/ut-infraai/kcert/blob/main/docs/ORDERED_TILE_CONV.md), [TF32 contraction](https://github.com/ut-infraai/kcert/blob/main/docs/TF32_MMA_CONTRACTION.md), [A100 TF32 MMA envelope](https://github.com/ut-infraai/kcert/blob/main/docs/A100_TF32_MMA_NUMERICAL_ENVELOPE.md), [A100 FP16 MMA envelope](https://github.com/ut-infraai/kcert/blob/main/docs/A100_MMA_NUMERICAL_ENVELOPE.md) and [Hopper `wgmma` envelope](https://github.com/ut-infraai/kcert/blob/main/docs/H100_WGMMA_TF32_ENVELOPE.md).
- Kernel packages: [TF32 GEMM](https://github.com/ut-infraai/kcert/tree/main/bench/kernelbench/l1/gemm/tf32_mma_gemm), [split-TF32 GEMM](https://github.com/ut-infraai/kcert/tree/main/bench/kernelbench/l1/gemm/split_tf32) and [Hopper `wgmma`](https://github.com/ut-infraai/kcert/tree/main/bench/kernelbench/l1/gemm/tf32_wgmma).
