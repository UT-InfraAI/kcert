# Shared compiler work for AWQ GEMV

This guide records the earlier ordered-pass checkpoint. The
[full AWQ GEMV optimization report](AWQ_GEMV_REPORT.md) covers the later fusion,
packed arithmetic, and paired-decode work. Its final verified result is
18.464 microseconds on the measured K=N=4096 A100 case.

This guide records the compiler sequence for AWQ GEMV. The immutable input MLIR
specifies FP16 dequantization followed by separate FP32 products and an ordered FP32 sum.
The caller contract includes every initialized FP16 input pattern, partial reductions,
empty reductions, and zero or one vector. The wider package supports K=N=4096 and group size 128.

The earlier ordered-tiling candidate measures 25.456 microseconds on A100 80 GB PCIe,
compared with 36.616 microseconds for its matched control and 12.364 microseconds for Marlin.
The [tiling report](../bench/problems/awq_gemv/optimizations/tiling_followup/REPORT.md)
records inputs, timing scope, output checks, compiler costs, and implementation identities.
That checkpoint has a gap of about 2.06 times. The backend already reuses group metadata after ordered tiling.
The [quotient-factoring checkpoint](../src/forms/tile_quotient/README.md) provides a shared exact pass and produces the same native code on this source.
Reduction scheduling and packed arithmetic are the next performance extensions.

## Implemented compiler path

| Extension | Effect | Guide |
| --- | --- | --- |
| Source-bound numerical policy | Keep a checked complete-output limit for the immutable source | [Numerical contract](AWQ_GEMV_NUMERICAL_CONTRACT.md) |
| `parallel-half-dot-fp16` | Form guarded strided worker sums with complete original fallback | [Parallel reduction study](../bench/problems/awq_gemv/optimizations/parallel_k/REPORT.md) |
| `gpu.coalesce_workgroups` | Put several logical outputs in one physical block | [Coalescing](COALESCED_WORKGROUPS.md) |
| `loop.unroll_hint` | Supply a checked advisory downstream unroll count | [Unroll hint](../src/forms/loop_unroll_hint/README.md) |
| Integer operand and address rewrites | Simplify checked current-stage scalar expressions | [Owned exact rewrites](OWNED_EXACT_REWRITES.md) |
| `floating.half-dot.fma` | Fuse a checked exact widened-half product and FP32 addition | [Exact FMA](HALF_DOT_FMA_GUIDE.md) |
| `memory.load.hoist`, `sequence.readonly.swap` | Move independent local operations in admitted GPU stages | [Load scheduling](../src/forms/load_schedule/README.md) |
| Checked native argument metadata | Retain caller separation and index bounds after numerical passes | [Compiler reference](COMPILER_REFERENCE.md) |
| `loop.tile_ordered` | Group worker callbacks in order and retain a cleanup tail | [Ordered tiling](../src/forms/loop_tile_ordered/README.md) |

Ordered tiling is registered in catalog version 8. Its complete proof build,
135 component assumption checks, 37 formal examples, and five public API tests pass.
The expanded audit closes 9,660 strict entries with zero axioms; all 410 reviewed
numerical dependency sets remain unchanged. The existing API suites and nine full native cases pass.
The [status ledger](project/results.md) records validation results.

## Tiling example

A worker with lane 3 and stride 32 visits rows 3, 35, 67, and 99.
Those rows share quantization group zero when the group size is 128.
A tile width of four exposes that common group:

```text
groups = rows / 128
carry = initial
for group in [0, groups):
    for offset in [0, 4):
        row = lane + group * 128 + offset * 32
        carry = original_body(row, carry)
for row in [lane + groups * 128, rows) step 32:
    carry = original_body(row, carry)
```

The actual candidate uses a scoped wrapper to keep generated SSA values local.
The compiler checks lane and row ranges, signed index bounds, carry types,
actual decoded equality, candidate completion, and the unchanged publication suffix.
Shared theorems establish complete caller-memory refinement for the same caller domain.
The exact step adds zero numerical error.

```python
from runtime.search.source_structure import emitted_loop_paths

compiler.apply(compiler.propose(
    "parallel-half-dot-fp16", [13, 2, 8], integers=[32]))
worker = emitted_loop_paths(compiler.emit())[0]
compiler.apply(compiler.propose("loop.tile_ordered", worker, integers=[4, 32]))
compiler.apply(compiler.propose("gpu.coalesce_workgroups", [], integers=[8]))
emission, receipt = compiler.artifact()
```

Apply tiling before loop hints and coalescing. The current phase factory describes
one logical workgroup before coalescing. The requested stride can come from a checked
GPU launch query. The original caller needs no tiling witness or execution proof.

## Next shared transformations

1. Derive quantization-group identities within a full tile. In this example,
   `row / 128 = group`. Use that equality to simplify metadata addresses.
2. Hoist stable readonly scale and zero-point loads into group setup.
   Check operand scope, defined accesses, memory stability, and nonempty inner execution.
   Keep the original cleanup and complete fallback.
3. Add shared independent-accumulator and reduction-tree passes. Prove their
   complete-output contribution under the selected policy, including communication and framing.
4. Connect FP32-accumulator MMA to fragment transport, execution, lowering,
   and a pass-specific complete-output containment proof.
5. Add asynchronous-copy and double-buffer pipelines when a measured candidate needs them.
   Their proofs must establish initialized reads, completion, and safe reuse.

Benchmark each accepted checkpoint against the control and matched native references.
Retain regressions and unchanged binaries as evidence for the next choice.
Kernel packages supply input programs, contracts, data, and schedules.
The shared pass modules supply transformation and admission proofs.

## Numerical and target boundaries

The default output profile remains `fp16-rounded-dot/v1`.
Exact passes retain its original selected limit and add zero error.
Reordered reductions and MMA need a proved complete-output contribution within that limit,
or an explicitly selected output profile with a different limit.
Composition checks the accumulated contribution against the immutable source policy.

The [FP32-accumulator MMA envelope](A100_FP32_MMA_NUMERICAL_ENVELOPE_PROPOSAL.md)
is an explicit target-conformance premise with native diagnostic evidence.
Native MMA is still outside the public instruction and pass registry.
The approved instruction envelope must be connected to complete-output containment
before a compiler pass can use it.
