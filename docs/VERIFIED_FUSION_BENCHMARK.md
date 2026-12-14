# Registered AWQ GEMV fusion benchmark

This report records the earlier catalog-version-12 study. The
[current report](PACKED_ARITHMETIC_INTEGRATION.md) adds the registered common-scope
fusion and packed FP16 multiply measurements from catalog version 14.

The complete readonly-fusion launch proof is connected to the compiler.
Catalog version 12 registers `loop.fuse_current_readonly_members`.
Both tested candidates use registered passes and replay-bound native receipts.

The existing parallel and coalesced control is still faster. Fusion with the wide
layout takes 37.08 us. Adding a direct unroll hint takes 45.46 us. The control
takes about 24.75 us. Matched Marlin takes 12.34 us.

![Latency by registered transformation sequence](validation/packed_output_tiles/registered-fusion/latency.svg)

## Measurements

| Program | Random (us) | Cancellation (us) | Registers per thread | Shared memory | Stack |
| --- | ---: | ---: | ---: | ---: | ---: |
| Registered parallel and coalesced control | 24.752 | 24.640 | 48 | 2 KiB | 0 B |
| Registered fusion and wide layout | 37.084 | 37.064 | 46 | 16 KiB | 0 B |
| Registered fusion, unroll 16, and wide layout | 45.456 | 45.404 | 64 | 16 KiB | 120 B |
| vLLM Marlin, FP32 reduction | 12.344 | 12.344 | External | External | External |

The unroll variant has its own matched run. Its control measures 24.736 and
24.652 us. Both studies use the same A100 80 GB PCIe GPU1 on `h100-host` and pinned
vLLM 0.30.0. Each measurement has 30 samples with 128 resident CUDA graph calls
per sample. Device launch and execution inside the graph are included.
Compilation, transfers, input packing, oracle work, and graph construction occur
outside timing. External baselines have finite accuracy checks.

Each timing fixture checks all 4096 output values against the immutable source
and the existing FP16 output policy. The cancellation fixture has exact source
bits. Both registered candidates also pass all 11 native validation cases. These checks
cover caller domains, inactive outputs, exceptional values, and all 65,536 FP16
scale encodings. They check complete output and guard bytes.
The [evidence index](validation/packed_output_tiles/registered-fusion/evidence.json)
records the result files, receipts, emitted MLIR, PTX, and SASS.

## Compiler recipe

```text
parallel-half-dot-fp16, 32 workers
coalesce 8 workgroups
leader unroll hint, 32
coarsen participants, factor 2
fuse current readonly members
optional direct row unroll hint, 16
coalesce 8 workgroups
```

The final launch has 64 blocks of 1024 threads. Each physical thread computes two
logical output members. Contract-derived argument metadata is enabled. The
source contract, FP32 carries, and `fp16-rounded-dot/v1` output policy stay equal
to the original registered anchor.

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 \
  bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-verified-fusion
```

Add `--row-unroll 16` to build the second variant. Receipts keep the pass schedule,
source and compiler identities, target, policy, and inspected native resources.
Native compiler and hardware conformance remain explicit external premises.

## What the results change

Fusion alone does not give the earlier measured gain. The useful experimental
recipe also tiles the fused row loop. That recipe measured 21.72 us. The manual
packed FP32 reference measured 18.84 us. These earlier results keep their
experimental status in the [pass-order report](GENERATED_FUSION_BENCHMARK.md).

A direct unroll hint gives a different native schedule from explicit tiling. Its
higher register count and stack use accompany a further latency increase.
Hardware counters were unavailable, so these measurements do not identify one
stall cause.

The current verified winner remains the control. The next shared work must
connect ordered tiling to the current fused stage and put independent arithmetic
lanes in one scope for packed lowering. A generic complete-prefix launch adapter
now supplies launch admission and exact final-memory refinement for such shared
transformations. The packed FP16 add and multiply contract has been reviewed and
saved as target definitions. Packed arithmetic is not used in these binaries.

## Correctness checks

The complete launch checkpoint passed 11,125 strict zero-axiom entries and all
430 exact numerical dependency checks. The registered bridge adds 29 closed
entries. The tuple printer adds seven closed entries. The approved packed target
adds 12 closed entries. Four generic prefix-launch theorems also close without
axioms. The final full audit passes all 11,177 strict entries and all 430 numerical
dependency checks. A final production build also passes.

Six registered fusion API tests pass. They cover replay, caller budgets, stale
requests, malformed requests, following coalescing, and tuple-loop discovery for
registered unrolling. Eight experimental-boundary tests also pass. Fourteen
frozen-prefix helper tests cover fresh caller and resource checks and stale
source detection.
