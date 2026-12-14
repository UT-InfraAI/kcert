# Torque GPTQ W4A16 GEMV

Parent: [#197](https://github.com/ut-infraai/kcert/issues/197).
Stage composition: [#203](https://github.com/ut-infraai/kcert/issues/203).
Nested-fold native observations: [#214](https://github.com/ut-infraai/kcert/issues/214).
The optimized checked pipeline passes complete bit comparisons on all seven
shapes and two seeds on GPU1. It averages 1.240× Base-2pass and 1.011× Lop3-Exact.
The optimization report records shape variation, exact native FMA
proofs, selected schedules and archived measurements.

The external reference is Torque revision
`ddb650c91af2b004a1c0741410c60bd2136e51fd`, file
`workloads/gptq_kernels_fp16/benchmark_gptq.cu`, SHA256
`adfbbe0d4a40f0cf102b4c0ea6042a56756fab92b81d51d3b1a514af4b54b286`.
The target functions are `gptq_gemv_baseline_pass1`,
`gptq_gemv_lop3_exact_pass1`, and `gptq_reduce_partial`.

## Source and caller domain

`suite.Shape.source(stage)` generates ordinary serial MLIR for `pass1`,
`reduce`, or the `single` alternative. Each has its own contract and witness.
K must be positive and
divisible by 128; N must be positive. This initial domain covers all seven issue
shapes. Partial K tiles remain outside this package's domain.

| Storage | Layout and type |
| --- | --- |
| weights | `[K/8, N]` uint32, eight consecutive K nibbles per word |
| scales, zeros | FP16 `[N]`, no groups or act-order |
| activation | FP16 `[K]` |
| partial | FP32 `[K/128, N]` |
| output | FP32 `[N]` |

The first pass starts each tile/column accumulator at positive FP32 zero and
visits 128 K values in ascending order. Dequantization is a rounded FP32 multiply
followed by subtraction; accumulation is an explicit FP32 FMA. The source spells
subtraction as addition of the zero point multiplied by negative one, using the
existing public arithmetic fragment. Direct `arith.subf` parses but is not
admitted by the tested compiler. The finite oracle implements the reference's
multiply/subtract/FMA trace independently using host `fmaf`.

Pinned CUDA 12.3 `nvcc -O3 -arch=sm_80 -std=c++17 -ptx` on the original source
emits `mul.f32`, `sub.f32`, then `fma.rn.f32` for each baseline term. This is
instruction inspection, not a proof of CUDA correspondence. Raw NaN payload
correspondence between subtraction and the source spelling is not established.
The modeled KDSL source retains its own exact semantics for admitted callers;
the independent external-oracle checks cover finite inputs.

The second pass starts at positive zero and adds partials serially in ascending
tile order. It must retain this grouping; flattening K or introducing a reduction
tree changes rounding. Output remains FP32.

The `single` alternative uses a nested tile fold and inner FMA fold to compute
the same final output without a caller-visible partial buffer. It uses a
zero-or-one runtime batch count. Model execution, decoding, mapping and replay
pass. Generic strict initialized-byte comparison supports native execution even
though its specialized arithmetic descriptor is unsupported.

The first pass accepts a runtime active tile count from zero through K/128.
The second accepts a runtime batch count of zero or one. A zero count leaves
output bytes untouched; a partial tile count writes only the corresponding
prefix of the partial buffer. Full computation uses K/128 and one respectively.
These bounded runtime counts also let the compiler derive source-bound native
arithmetic observations.

Contracts require initialized readable inputs and separate writable output
storage. Input views may alias each other. Output storage may initially be
undefined. Typed alignments are four bytes for weights and FP32 buffers and two
bytes for FP16 buffers. Witnesses retain sixteen initialized allocation-tail
bytes. The checked pipeline connects both stages over one caller
allocation table, with private workspace initialized once at setup.

## Reproduce

Activate the pinned proof/MLIR environment and build the compiler in this checkout:

```sh
make proof
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 test/local/test_torque_gptq_reference.py -v
PYTHONPATH=. python3 bench/problems/torque_gptq/preflight.py \
  --executable outputs/public-native/source_core --output outputs/torque-gptq/intake
```

The runner saves exact stage MLIR, contracts, witnesses, decoder emission, fresh
replay records, mapping proposals, and result metadata. It compares complete
initialized caller bytes against the independent oracle, including output tails.
A mapping refusal is recorded explicitly and does not count as an optimized
candidate. Use `--k 256 --columns 7` to exercise multiple tiles and odd N.
The runner checks zero and partial active counts and rejects an excessive count.

On the recorded native toolchain, validate the separate mapped stages with:

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/torque_gptq/native_checks.py \
  --output outputs/torque-gptq/native
```

The native runner checks two finite seeds, inactive outputs, a one-tile prefix,
the full two-tile caller, complete input/output allocation bytes, and 32-byte
external guards. It requires fresh replay and receipt-bound binaries.

## Checked pipeline and timing

The [generic pipeline interface](../../../docs/SOURCE_PIPELINES.md) binds sources,
exact registered passes, argument maps, shared allocations, replay and native
build receipts. Every later read region must be initialized at setup. The first
pass overwrites the complete workspace before the reduction reads it. Both
launches use the same stream, and workspace lifetime covers the complete pair.

```sh
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/torque_gptq/benchmark.py \
  --output outputs/torque-gptq/benchmark
```

This checks complete raw output bits, preserved inputs and allocation tails
before and after matched resident timing against pinned Base-2pass and
Lop3-Exact. The report gives measured gains and limitations.

The current machine exposes an idle A100 as physical GPU1. GPU0 is occupied and
must not be used for this study. Native commands must set `CUDA_VISIBLE_DEVICES=1`
before importing CUDA adapters. The system-default toolkit is CUDA 13.0, while
the pins require CUDA 12.3. The exact pinned toolkit is available on the shared
filesystem. The report gives the local path override and reproduction commands;
historical pins are unchanged.

## Optimization plan

1. Validate the mapped stages, then establish a checked composition or equivalent
   source for the full computation.
2. Validate the emitted baseline on GPU1 against an independent raw-bit oracle
   and fresh Base-2pass outputs, including multiple tiles, odd N, signed zeros,
   subnormals, allocation guards, and all issue shapes.
3. Measure both launches together with resident allocations and scratch; compare
   fresh Base-2pass and Lop3-Exact with matched data and timing scope.
4. Test launch dimensions and two-outstanding-word load scheduling. Prototype
   missing transformations using the manual MLIR experiment interface, retain
   their unverified status, and use repeatable gains to choose shared proofs.
5. Reproduce the selected structure with registered passes, fresh replay and
   receipt-bound binaries, then repeat complete validation and timing.
