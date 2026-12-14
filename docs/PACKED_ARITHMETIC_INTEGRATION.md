# Packed FP16 compiler integration

The reviewed packed FP16 contract is enabled in the A100 profile. Catalog
version 13 added `floating.pack_half2`. Catalog version 14 adds common-scope
readonly fusion. Catalog version 15 adds source-checked paired INT4 decode.
The half2 pass groups two independent strict FP16 operations. The prover uses their two scalar operations as the reference.
Native emission uses `add.rn.f16x2` or `mul.rn.f16x2`.

## Registered paired INT4 decode

The shared `integer.pack_int4_decode/v1` pass is proved and registered in catalog
v15. It checks source load addresses, masks, and bit positions before native
emission. A shared readonly branch join keeps equal exported facts after
coalescing changes local SSA names. This adds no target or numerical premise.

The fastest new verified AWQ recipe takes 18.464 us on the random fixture and
18.440 us on dyadic input. Prior selected tiling takes 23.096 us on random
input. Marlin FP32 reduction takes 12.240 us in the same matched run.
All compiler variants match the control output bits on both fixtures.
The untiled paired-and-packed recipe passes all 11 extended native cases,
including all FP16 scale encodings and fallback.
The selected tiled recipe also passes a 129-row cleanup case with uninitialized
output; all 4096 outputs and all guards match the source.

All 11,729 strict audit entries close with zero axioms. All 430 numerical
dependency sets match review. Both sealed backends agree; 21 model examples
and 33 affected API tests pass. The component audit has 389 zero-axiom entries.
The [paired-decode report](PAIRED_INT4_DECODE.md) gives the proofs, recipes,
latency graph, host costs, and evidence index.

## Earlier registered tiling result

Ordered tiling now accepts the actual fused current stage. The selected scalar
pipeline takes 23.04 us, down from 38.88 us for untiled fusion. This is a 1.69-times
speedup. It also improves on the earlier 24.73 us parallel and coalesced control.
Marlin takes 12.34 us in the same run. Our selected latency is still 1.87 times
Marlin's latency.

![Registered fused-stage tiling timings](validation/packed_output_tiles/current-prefix-tiling/latency.svg)

| Pipeline | Random (us) | Dyadic (us) | Registers | Shared memory |
| --- | ---: | ---: | ---: | ---: |
| Earlier parallel and coalesced control | 24.728 | 24.624 | 48 | 2 KiB |
| Common-scope fusion, eight groups | 38.884 | 38.868 | 44 | 16 KiB |
| Fusion and packed multiply, eight groups | 38.968 | 38.952 | 44 | 16 KiB |
| Fusion and ordered tile 16, eight groups (selected) | 23.040 | 23.028 | 50 | 16 KiB |
| Packed multiply and ordered tile 16, eight groups | 23.368 | 23.352 | 50 | 16 KiB |
| Fusion and ordered tile 16, four groups | 24.396 | 24.464 | 50 | 8 KiB |
| vLLM native AWQ, split 8 | 19.388 | 19.312 | External | External |
| vLLM Marlin, FP32 reduction | 12.344 | 12.336 | External | External |
| vLLM Marlin, FP16 reduction | 12.552 | 12.540 | External | External |

This is one matched A100 80 GB PCIe GPU1 study. The shape is M=1, K=N=4096,
with group size 128. Both GPUs were idle before the run. vLLM is pinned to 0.30.0.
Each median uses 30 samples with 128 resident CUDA graph calls per sample.
CUDA events include device execution and graph-internal launch cost.
Compilation, transfers, weight repacking, static workspace setup, caller checks,
oracle work, and graph construction occur outside timing. The Marlin measurement
includes its normal reduction and output kernels. Hardware counters were unavailable.

All five registered variants match the earlier control's output bits on both
fixtures. Each check covers all 4096 outputs and guard bytes. The random control
and candidate differ from the immutable serial FP16 source by at most 0.0625.
They pass the source's per-output FP16 budget check. The dyadic fixture is exact.
The external baselines have finite output diagnostics; they have no compiler proof.

The scalar and packed eight-group candidates each pass all 11 extended caller
cases. These cover empty domains, group boundaries, undefined output storage,
exact and exceptional-value fallback, random finite inputs, all 65,536 FP16
scale encodings, signed zeros, and subnormals. The four-group candidate has
the two timing-fixture checks only.

### What changed in the compiler

The shared prepared-prefix consumer checks the actual current source and candidate.
It checks the retained barrier, suffix, signature, scratch declarations, descriptor
layouts, and entry bounds. Source-entry facts come from the actual initializer
and physical participant. A finite context checker moves the local tiling law
through unchanged sequences and void conditional scopes. Successful source
execution supplies completion for the retained publication tail.

Precise capture facts let the checker recover the lane range and loop controls
inside the fused scope. Ordered tiling then keeps the same row order and FP32
carries. Its generated cleanup loop handles the remaining rows. Copied packed
macros get fresh helper names with equal scalar expansion. The complete decoded
candidate check and native name-uniqueness check remain active.

All this work is shared compiler infrastructure. Kernel requests contain source
paths and finite pass parameters. They contain no proof callback. The default
`fp16-rounded-dot/v1` policy and caller domain stay unchanged. This checkpoint
adds no target or numerical premise. Native compiler and device conformance
remain explicit premises.

The [local rewrite guide](LOCAL_REWRITE_REUSE.md) maps these checks to their
implementation and explains the current context limits. The full audit closes
all 11,513 strict entries with zero axioms. All 430 numerical dependency sets
match their reviewed policy. Both sealed backends build; 59 focused model
examples and 22 affected public API tests pass.

### Recipe and measured host costs

The existing passes still do most of the work. Parallel reduction creates 32
lanes. Initial coalescing groups eight workers. A row-loop unroll hint exposes
32 iterations. Participant coarsening assigns two adjacent output columns to
one participant. Common-scope fusion combines their readonly row work.

The selected recipe adds ordered tiles of width 16 and an inner unroll hint.
The measured gain covers this combined recipe; the study does not isolate the hint.
Final coalescing chooses eight groups. Each launch has 64 blocks of 1024 threads.
The tiled kernels use 50 registers and 16 KiB shared memory, with no local
storage or stack. The four-group variant has 128 blocks of 512 threads.

```sh
python bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-tiled --flat-scopes --tile --wide-groups 8
```

Add `--pack-half2` to reproduce the packed variant. Use `--wide-groups 4` to
reproduce the smaller launch grouping. Both choices were slower here. Packing
the multiply pair alone does not close the remaining gap to Marlin.

The scalar recipe takes about 69 seconds for eight checked pass requests.
Native build, replay, and resource inspection take another 63 seconds.
The packed recipe takes about 82 seconds for nine requests and 66 seconds for
native build and replay. These are host construction costs. They add no work
to the timed GPU calls. The report does not assign a percentage of proof-authoring
time to individual lemmas.

The [evidence index](validation/packed_output_tiles/current-prefix-tiling/evidence.json)
records exact receipts, MLIR, PTX, SASS, build costs, proof logs, source hashes,
and all timing samples. The [plot script](validation/packed_output_tiles/current-prefix-tiling/plot.py)
rebuilds the graph from the saved final matched run.

## Checked path

Start with two independent multiplies:

```mlir
%low = arith.mulf %x0, %y0 : f16
%high = arith.mulf %x1, %y1 : f16
```

The pass checks the operation names, operand and result types, empty fast-math
flags, and the absence of a dependency from the first result to the second
operation. A typed macro records the original scalar expansion. The decoder
checks existing operands and fresh result names.

The serial consumer uses the shared complete source-step checker. The owned
consumer compares every decoded kernel field used by preparation and execution.
Equal scalar expansion lets it transfer the current launch admission and exact
output theorem. Caller conditions, numerical history, FP32 carries, and output
budgets stay equal to the current stage. A kernel agent supplies a source path.
It does not supply a proof callback.

The target-aware printer checks packed arithmetic support and scalar FP16
nearest-even support. It gives each packed instruction a fresh textual name.
Caller-derived no-alias and index-bound metadata use separate names. Existing
rewrite visitors count a macro by its scalar expansion and keep it atomic.
The search helper follows the same position convention. Registered passes still
check each proposed path against the current normalized source.

The [pass guide](../src/forms/floating_half2/README.md) gives an API example and file
map. The [approved target proposal](FP16_PACKED_ARITHMETIC_CONTRACT_PROPOSAL.md)
defines lane results. Arithmetic NaNs follow the existing result relation.
Loads and stores keep their actual bits. Native compiler and device conformance
remain explicit premises.

## Packed-arithmetic registration validation

Both sealed compiler backends build. Public API tests cover acceptance, empty
fast-math flags, dependent lanes, mixed operations, malformed parameters, stale
requests, changed replay records, and backend agreement. The affected existing
fusion, arithmetic, scheduling, and unroll suites also pass.

Eight Rocq regression examples check typed scalar expansion, missing operands,
SSA result reuse, lane dependencies, and disabled target support. Native A100
checks run both packed operations through the registered API and inspected
receipts. They cover signed zeros, subnormals, overflow, infinities, signaling
NaNs, and inactive outputs. All five active-count cases pass. The full assumption
audit at that checkpoint passes all 11,425 strict entries and all 430 exact numerical dependency
sets. All earlier strict entries remain in the audit. The numerical policy
and its reviewed dependency sets are unchanged. A final production build is clean.

The [evidence index](validation/packed_output_tiles/packed-arithmetic/evidence.json)
records source snapshots, build logs, replay receipts, emitted MLIR, PTX, SASS,
and native comparison results.

## Earlier registered common-scope pipeline (before tiling)

The complete common-scope launch adapter is registered in catalog version 14 as
`loop.fuse_current_readonly_flat_members`. The AWQ recipe applies the registered
`floating.pack_half2` pass to one pair of strict FP16 multiplies. Final workgroup
coalescing accepts that typed macro. The packed instruction uses both scalar
multiplies as its reference.

The matched result is negative. Packed fusion takes 38.98 us against a
24.72 us verified control. It takes about
1.58 times the control latency. The scalar fused
variant is almost equal. Keep the existing parallel and coalesced control as the
selected recipe at that checkpoint.

![Registered common-scope AWQ timings](validation/packed_output_tiles/registered-flat-fusion/latency.svg)

| Pipeline | Random (us) | Cancellation (us) | Registers | Shared memory |
| --- | ---: | ---: | ---: | ---: |
| Parallel and coalesced control | 24.724 | 24.632 | 48 | 2 KiB |
| Common-scope fusion, eight groups | 38.888 | 38.896 | 44 | 16 KiB |
| Fusion and packed multiply, eight groups | 38.984 | 39.004 | 44 | 16 KiB |
| Fusion and packed multiply, four groups | 42.016 | 41.960 | 40 | 8 KiB |
| Marlin, FP32 reduction | 12.352 | 12.344 | External | External |

This is one matched study on A100 80 GB PCIe GPU1. The shape is M=1, K=N=4096,
with quantization group size 128. vLLM is pinned to 0.30.0. Each timing uses 30
samples with 128 resident CUDA graph calls per sample. CUDA events include device
execution and graph-internal launch cost. Compilation, transfers, repacking,
caller checks, oracle work, and graph construction occur outside timing.
Hardware counters were unavailable.

The eight-group candidates use 64 blocks of 1024 threads. The four-group
candidate uses 128 blocks of 512 threads. None uses stack or local memory.
All three candidates match the verified control's output bits on both fixtures.
All 4096 outputs and guard bytes pass. Each result also passes the immutable
source's FP16 output budget diagnostic. External baselines have finite output
checks only.

The eight-group scalar and packed candidates each pass 11 extended caller cases.
These include empty domains, undefined output storage, exceptional-value fallback,
all 65,536 FP16 scale encodings, signed zeros, and subnormals. The slower four-group
candidate has both timing-fixture checks; it did not receive the extended suite.

The packed candidate takes about 53 seconds to construct its seven checked pass
steps on the host. Native build, replay, and inspection take about 46 seconds.
These are build costs. They add no time to the timed GPU calls. The new scope and
launch proofs are shared compiler work. This experiment adds no AWQ-specific
proof callback.

The [complete pass guide](READONLY_SCOPE_FUSION.md) explains the source-to-launch
argument. The [evidence index](validation/packed_output_tiles/registered-flat-fusion/evidence.json)
contains 56 compressed artifacts. They include exact receipts, MLIR, PTX, SASS,
resource inspection, correctness results, the full assumption audit, and every
timing sample. The source manifest matches all 1,445 frozen model files to this
checkout. The [plot script](validation/packed_output_tiles/registered-flat-fusion/plot.py)
rebuilds this graph from the saved timing JSON.

## Earlier AWQ feedback measurements

The following studies preceded the registered common-scope benchmark. The
registered control was the fastest fully verified candidate at about 24.75 us in those studies. The most useful
literal MLIR prototype takes 18.46 us. The current registered path completes scope fusion and tiling. The prototype still needs a checked paired layout. Matched Marlin takes about 12.35 us.

![AWQ GEMV latency by transformation](validation/packed_output_tiles/packed-arithmetic/feedback-search/latency.svg)

The graph shows the random fixture. Each candidate comes from a separate matched
study on A100 80 GB PCIe GPU1. The shape is M=1, K=N=4096, with quantization group
size 128. Each measurement has 30 samples and 128 resident CUDA graph calls per
sample. Device execution and graph-internal launch cost are included.
Compilation, input transfers, packing, caller checks, and oracle work occur
outside timing. Hardware counters were unavailable.

| Change | Assurance | Random (us) | Cancellation (us) |
| --- | --- | ---: | ---: |
| Parallel and coalesced control | Registered | 24.740 | 24.656 |
| Fusion and wide layout, eight groups | Registered | 37.084 | 37.064 |
| Fusion and wide layout, four groups | Registered | 40.064 | 40.032 |
| Tiled fusion | Experimental | 21.712 | 21.728 |
| Join the two worker scopes | Experimental | 23.064 | 23.088 |
| Join scopes and pack both FP16 multiplies | Experimental | 23.384 | 23.392 |
| Paired int4 decode and packed FP16 multiply | Experimental | 18.464 | 18.488 |
| Check the paired layout inside each row iteration | Experimental | 38.744 | 38.748 |
| Check the paired layout outside both row loops | Experimental | 22.580 | 22.556 |
| Matched Marlin, FP32 reduction | External baseline | 12.348 | 12.368 |

Matched controls range from 24.632 to 24.752 us across these studies. Matched
Marlin FP32 results range from 12.336 to 12.368 us. The
[evidence index](validation/packed_output_tiles/packed-arithmetic/evidence.json)
contains the complete per-study timings, receipts, source changes, generated
MLIR, PTX, SASS, resource reports, and output checks. The
[plot script](validation/packed_output_tiles/packed-arithmetic/feedback-search/plot.py)
reads the saved study results.

The registered four-group variant uses 128 blocks of 512 threads. It uses 40
registers per thread and 8 KiB shared memory. The earlier eight-group variant
uses 64 blocks of 1024 threads and 16 KiB shared memory. Reducing the second
coalescing factor gives no useful latency gain. Use `--wide-groups 4` with the
[registered fusion builder](../bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py)
to reproduce this candidate. The compiler still checks the requested factor.

Both scope-combination prototypes use 50 registers per thread and 16 KiB shared
memory. Packing the two multiplies alone gives no gain over joined scalar code.
The direct paired-decode prototype uses 44 registers and 16 KiB shared memory.
Both guarded variants use 46 registers and 16 KiB shared memory. None of these
prototypes uses stack space.

All experimental candidates match the registered control's actual output bits
on both timing fixtures. Each fixture checks all 4096 outputs and guard bytes.
The external baselines pass the per-output FP16 budget checks on these fixtures.
These finite checks do not establish universal refinement or complete caller
domain coverage. The earlier registered eight-group and unroll variants also
have separate extended caller validation in the
[fusion report](VERIFIED_FUSION_BENCHMARK.md).

The earlier guarded single-lane bias conversion took 24.82 us against a matched
24.74 us control. It remains a negative result in the
[saved study](validation/packed_output_tiles/packed-arithmetic/int4-bias/timing.json.gz).

## Why paired decode helps

Coalescing puts neighboring output columns in neighboring virtual participants.
Coarsening by two gives one physical participant two adjacent columns. The
selected mapping starts each pair at an even column. Both columns therefore
read the same packed weight word and zero word. Their four-bit fields are 16
bits apart in the AWQ storage permutation.

The prototype reads these fields into the low and high halves of a 32-bit word.
It adds the existing FP16 bias constants and uses `add.rn.f16x2` for both integer
differences. The existing integer-to-FP16 identity is exact on these nibble
values. `mul.rn.f16x2` then applies both scales. The FP32 carries, reduction order,
caller contract, and default FP16 output policy stay equal to the control.

The direct candidate assumes the required address and bit-position relations.
A verified pass must derive them from the current MLIR, or guard them and keep
the exact scalar fallback. Checks inside every row iteration raise latency to
38.74 us. Moving the checks before both row loops lowers it to 22.58 us. The
guard checks column word offsets, row and group strides, masks, and bit shifts.
Its false branch runs the original unfused members.

The direct candidate cuts latency by about 25% relative to its matched control.
It remains about 1.5 times slower than Marlin. These measurements support shared
layout analysis and paired decode. They give little reason to prioritize the
per-row guarded form.

## Shared proof integration

The shared scope work now lives in `analyses/`. The certificate builder checks
readonly effects, bounded identities, SSA renaming, and separation from the
other lane. Successful source execution supplies capture values, typed outputs,
and absent local bindings. A common scope binds both capture lists and
interleaves both primitive chains. The complete source theorem returns the same
typed values and unchanged memory.

The scope checkpoint has 82 strict audit entries and 23 compiled checks. The
complete compiler integration adds 105 strict entries. Its 124-entry component
check also covers the 19 changed coalescing declarations. All entries close with
zero axioms. The full audit passes all 11,425 strict entries and all 430 exact
reviewed numerical dependency sets.

The [scope proof guide](READONLY_SCOPE_FUSION.md) gives the local
file map. The [registered pass guide](READONLY_SCOPE_FUSION.md) explains the
complete path through admission, generated MLIR, arbitrary launch schedules,
caller observations, and packed arithmetic. A kernel agent supplies finite
source paths and pass parameters. The compiler constructs the certificate.

Both sealed backends build. All 37 affected API tests pass. They cover replay,
source results, caller domains, output budgets, half2 composition, subsequent
coalescing, and rejected requests. Three new model examples check readonly
execution and both fusion guard outcomes. The scalar and packed eight-group AWQ
kernels each pass all 11 extended native caller cases. Native compiler and
hardware conformance remain external premises.

## Remaining shared work

The common-scope source, sequential adapter, carried-loop law, normalized
builder, complete prefix adapter, and launch transport are complete. The
registered pipeline composes fusion, packed arithmetic, and final coalescing.
The FP32 carries and default FP16 output policy stay unchanged.

The fused-stage ordered-tiling consumer is complete. The next measured shared
candidate is paired int4 decode. It must derive common word addresses and bit
positions from the current source, or use a checked outer guard with exact
fallback. The nibble conversion identity is already proved. The earlier
18.46 us direct prototype remains experimental until its actual source and
complete launch have the required checks. Measure the registered candidate
again after that layout work.
