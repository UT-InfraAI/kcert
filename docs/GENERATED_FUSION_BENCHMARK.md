# AWQ GEMV: generated fusion and pass order

The compiler-generated row-fusion recipe measures **21.720/21.704 us** on random
and cancellation inputs. Its matched verified control measures 24.744/24.628 us.
The random-input latency drops by 12.2 percent. Matched Marlin measures
12.348/12.344 us, so the generated recipe takes 1.76 times the Marlin latency.

The candidate remains `experimental-unverified`, with `formal_refinement: false`.
The shared local and whole-launch laws are proved. The complete prepared-launch
adapter and public fusion registration are now implemented. The separate
[registered benchmark](VERIFIED_FUSION_BENCHMARK.md) records the verified untiled
and direct-unroll results. The tiled recipe in this report remains experimental.
The measurements use FP32 carried sums under the unchanged
`fp16-rounded-dot/v1` output policy.

![Latency by transformation sequence](validation/packed_output_tiles/fusion-source-execution/benchmark/latency.svg)

The shape is M=1, K=N=4096, with quantization groups of 128 rows.
The device is the A100 80 GB PCIe GPU1 on `h100-host`.
GPU1 was shared. Each study retains its matched controls and device conditions.

## Tested programs

| Transformation sequence | Random (us) | Cancellation (us) | Registers | Shared memory |
| --- | ---: | ---: | ---: | ---: |
| Registered verified control | 24.744 | 24.628 | 48 | 2 KiB |
| Add participant coarsening, factor two | 43.584 | 43.628 | 48 | 2 KiB |
| Fuse the tiled wrappers | 43.696 | 43.756 | 48 | 2 KiB |
| Widen the coarsened program | 27.384 | 27.372 | 64 | 16 KiB |
| Widen the wrapper-fusion program | 29.960 | 30.068 | 63 | 16 KiB |
| Fuse rows, then tile and widen | **21.720** | **21.704** | 54 | 16 KiB |
| Add the registered widened-half FMA pass first | 23.176 | 23.160 | 64 | 16 KiB |
| Retained manual packed FP32 reference | 18.840 | 18.824 | 44 | 12 KiB |
| Pinned matched Marlin | 12.348 | 12.344 | External | External |

The table combines three matched studies. Each row's source record contains its
own control, Marlin result, and all samples. The first, second, and third studies
measure random control latency at 24.744, 24.736, and 24.744 us. The final study
compares the selected row-fusion recipe, FMA variant, and manual reference together.
Every listed compiler candidate has zero local-memory and stack bytes.

These are resident CUDA-event measurements. Each fixture uses 30 samples with
128 graph calls per sample. Candidate order alternates between samples.
Device launch and execution inside the graph are included. Compilation, source
reconstruction, transfers, packing, oracle work, and graph construction occur
outside timing. The Marlin wrapper includes its output and reduction kernels.

## Why pass order matters

The first attempt applied ordered tiling before participant coarsening and
fusion. The tiling pass uses a single-iteration loop to keep generated variables
inside the original source scope. The actual tile and row loops are inside it.
The current fusion decoder selects the first member loop, so this order combines
the wrappers:

```text
one joint wrapper iteration:
    run all row calculations for the first output
    run all row calculations for the second output
```

The two full reductions stay separate. This candidate gives no measured gain
over coarsening alone.

The next recipe applies fusion before tiling. The selected loop is then the
actual reduction loop:

```text
for row = worker; row < rows; row += 32:
    update first output's FP32 carry and validity flag
    update second output's FP32 carry and validity flag
```

Ordered tiling now groups iterations of this joint loop. Each output keeps its
original row order. The compiler can place the paired row calculations together.
This sequence cuts the wide candidate's latency from about 27.4 to 21.7 us.

A second ordering constraint comes from the source decoder. Applying the second
coalescing step before fusion changes the expected two-member source form.
The decoder refuses that program. The accepted sequence applies fusion before
this final coalescing step. The initial failed build log is retained.

## How the compiler was used

The [recipe](../bench/problems/awq_gemv/optimizations/generated_fusion/build_fuse_then_tile.py)
starts from the original AWQ MLIR and its caller contract. It applies registered
parallel reduction, workgroup coalescing, a leader loop hint, and participant
coarsening. This gives the admitted source for the fusion experiment.

The experimental API then calls the checked current-source fusion builder.
The builder decodes the actual two member scopes, exports their setup values,
constructs the equality guard, and constructs the joint carried loop. It keeps
the original publication suffixes and an original-member fallback.
The preparation factory checks exact decoded candidate correspondence.

The recipe then uses the existing ordered-tile, loop-hint, and coalescing
constructors through the experimental interface. All subsequent artifacts keep
the experimental assurance label. The compiler constructs the tested row-fusion
program. The retained manual literal supplies a separate performance reference.

The useful sequence is:

```text
parallel reduction, 32 workers
coalesce 8 workgroups
leader loop hint, 32
coarsen participants by 2
fuse the current readonly row loops
tile the joint loop, width 16 and stride 32
inner loop hint, 16
coalesce 8 workgroups
```

The launch changes from 512 blocks of 256 threads to 64 blocks of 1024 threads.
Each physical thread computes two logical output members.

## Shared proof work

This checkpoint adds 41 shared declarations, including 34 proofs.
Five executable examples and one AWQ preparation helper check the finite premises.
Eight API tests check replay, refusal, immutable anchors, and assurance separation.
The complete fusion regression chain passes.

The new laws connect original source captures to remapped operands. Successful
source loops supply concrete valid index controls. Source setup execution supplies
typed captures and actual generated setup execution. The source loop evaluations
supply actual joint execution and typed results. Original suffix execution supplies
exact observed publication plans.

All 47 component audit entries close with zero axioms. The refreshed full audit
closes all 11,061 strict entries with zero axioms. It also checks the exact reviewed
dependency sets of 430 numerical constants. Target premises and the numerical
output policy stay unchanged. AWQ adds recipes and finite instantiation tests.
The transformation laws remain shared compiler work.

The [proof checkpoint](validation/packed_output_tiles/fusion-source-execution/README.md)
lists the source-execution modules. The [complete launch adapter](FUSION_COMPLETE_LAUNCH.md)
now constructs the per-participant plans and shared launch certificate. The
prepared-stage bridge and caller framing through scratch retirement remain open.
Fusion registration and normalized packed-arithmetic integration follow.

## Validation and the FMA result

All 4096 output cells match the verified control's bits on both timing fixtures.
Each result also passes its own norm-derived FP16 budget and the independent
layout check. The runner checks complete input bytes and output guards.
Outputs are reinitialized before each validation.

The extended native suite checks empty reduction, inactive output, partial
quantization groups, uninitialized output, exact and exceptional fallback,
random inputs, all 65536 FP16 scale encodings, and signed zeros and subnormals.
All 11 cases pass. Nine use exact finite bits and arithmetic NaN classes.
Two use the existing FP16 budget diagnostic. Every case checks complete input
bytes and allocation guards. The complete record is stored with the evidence.

The FMA variant is about 6.7 percent slower than the selected recipe on random
inputs. Register use rises from 54 to 64. Both variants pass the timing-fixture
checks. CUDA-event timing cannot identify the full cause of the slowdown.
Keep FMA out of this recipe until a separate measured change gives a gain.

The manual packed FP32 reference is about 15 percent faster than the generated
row-fusion program. It has a different lane arrangement, packed INT4 and FP16
operations, and a different guard structure. This comparison supports the next
shared integration work. It does not assign the remaining gap to one operation.

## Recorded cost and reproduction

The recorded native build and replay calls take about 76 seconds for the control,
82 seconds for coarsening, 60 seconds for wrapper fusion, and 80 seconds for wide
coarsening. The complete row-fusion script takes 124 seconds. The FMA script takes
141 seconds. These scopes differ: the last two times include construction of the
whole source recipe. They are separate from GPU latency and proof authoring.

Build the selected candidate with:

```sh
CUDA_VISIBLE_DEVICES=1 python3 \
  bench/problems/awq_gemv/optimizations/generated_fusion/build_fuse_then_tile.py \
  --output outputs/awq-current-row-fusion
```

Add `--fma` for the measured FMA alternative. `build.py` constructs the wrapper
controls and records the refused order. The
[evidence folder](validation/packed_output_tiles/fusion-source-execution/benchmark/)
contains all three timing records, samples, source versions, native code,
receipts, build logs, validation results, and the plot program.
