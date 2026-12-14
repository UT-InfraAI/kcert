# AWQ GEMV optimization report

This report covers the AWQ GEMV study from the first ordered
source through the registered paired-decode pipeline.
The results, shared passes, source programs, and validation records are retained in the repository.

## Result and scope

The best verified recipe takes **18.464 microseconds** on the random input and
18.440 microseconds on the dyadic input. The workload is one matrix-vector
product with K=N=4096 and 128-row quantization groups. The device is an A100
80 GB PCIe. In the same run, vLLM native AWQ with split count eight takes
19.448 microseconds. Marlin with its default FP32 global reduction takes
12.240 microseconds.

The new recipe cuts latency by 20.1 percent against the prior selected verified
recipe. It takes 1.51 times the latency of the matched Marlin implementation.
This remains a performance gap. The study establishes a result for this shape,
input families, target, and resident timing scope. It does not establish a
ranking across quantized models or end-to-end inference.

The final program comes from registered shared transformations. Its kernel
package supplies MLIR, a caller contract, input data, and pass parameters.
It supplies no kernel-specific production Rocq theorem or proof callback.
The numerical relation is the selected `fp16-rounded-dot/v1` policy. The native
compiler and GPU correspondence remain explicit assumptions of acceptance.

![Final matched AWQ GEMV latencies](validation/packed_output_tiles/paired-decode/latency.svg)

The vertical axis shows latency. The horizontal axis shows complete optimization
recipes. The reference lines come from the same run. The slow untiled result
shows why each useful pass still needs a measured composition.

## 1. The computation we started with

The AWQ package stores eight 4-bit weight values in each 32-bit word. Zero points use the
same packed format. Scales are shared across groups of 128 reduction rows.
The kernel decodes a weight, applies its scale, multiplies by an activation,
and adds the term to one output column.

The first package has K=256 and N=16. The wider package uses the same arithmetic
with K=N=4096. Both have zero or one active vector. The source runs as a simple
serial program. For each active output column, it visits active rows in order.

```text
for column in active_columns:
    accumulator32 = positive_zero
    for row in increasing_active_rows:
        q = decode_weight(row, column)
        z = decode_zero_point(row / 128, column)
        weight16 = round_f16(convert_f16(q - z) * scale[row / 128, column])
        product32 = round_f32(extend_f16(x[row]) * extend_f16(weight16))
        accumulator32 = round_f32(accumulator32 + product32)
    output[column] = round_f16(accumulator32)
```

This is explanatory pseudocode. The actual source has explicit types, packed
addresses, shifts, loop bounds, and separate FP32 multiply and add operations.
It has no fast-math flags. FP16 weight rounding is part of the source behavior.
The packing order is recorded in the shared [AWQ format](../bench/problems/awq_dequantize/format.json).

The [initial package](../bench/problems/awq_gemv/README.md) contains the fixed
small source, contract, oracle, and reproduction commands. The
[shape generator](../bench/problems/awq_gemv/optimizations/wide_parallel/suite.py)
builds the wider source and its contract. The final study archives its exact
[source MLIR](validation/packed_output_tiles/paired-decode/paired-tiled/source.mlir.gz)
and [contract](validation/packed_output_tiles/paired-decode/paired-tiled/contract.json.gz).

The contract describes more than the timing input. It permits partial and empty
reductions, an inactive vector, and every FP16 input encoding. Inputs must be
readable and initialized. Active outputs must be writable. Output storage is
separate from input storage. Ordinary input aliases are allowed when the view
conditions hold. Output storage can start uninitialized when the program writes
it before observation.

An inactive vector leaves output bytes unchanged. An active empty reduction
writes positive zero. Guards, inactive outputs, inputs, and allocation metadata
are part of the comparison scope.

## 2. Admission and the correctness argument

MLIR supplies typed compiler instructions and structured loops. Rocq checks
the shared proofs. Static single assignment (SSA) gives each local result one
definition. Local scopes keep iteration and worker values separate.

Admission establishes that every caller allowed by the contract has a complete
modeled source execution. The checker derives arithmetic ranges, defined SSA
operands, memory bounds, initialization, and loop completion from the source
and contract. The caller witness gives one concrete caller for checked use.
The shared admission theorem supports the full stated caller domain.

For example, the source selects a packed nibble with a shift from 0 through 28.
The derived range puts every shift below 32. Loop bounds also keep weight
addresses inside the readable view. Contract separation supplies read/write
independence where the transformation needs it.

The initial source exposed three reusable intake gaps:

| Shared extension | What the checker establishes | Main files |
| --- | --- | --- |
| Floating format conversion | Typed, defined FP16/FP32 extension and truncation, fresh results, and completion | [FloatingConversionTotality.v](../src/spec/ir/FloatingConversionTotality.v), [FloatingFormatAdmission.v](../src/analyses/admission/FloatingFormatAdmission.v) |
| Bounded variable shifts | A checked unsigned range keeps every shift below the operand width | [IntegerRangeAdmission.v](../src/analyses/admission/IntegerRangeAdmission.v), [ScalarShiftAdmission.v](../src/analyses/admission/ScalarShiftAdmission.v) |
| Ordered arithmetic output observations | The recognized readonly fold writes the complete declared output scope | [OrderedFoldObservation.v](../src/analyses/ordered/OrderedFoldObservation.v), [ArithmeticObservation.v](../src/analyses/base/ArithmeticObservation.v), [ArithmeticOutputGroups.v](../src/analyses/base/ArithmeticOutputGroups.v) |

Mapped intake also needed the existing remainder rule in the shared quotient
and remainder dispatcher. Later wider sources needed scalable scratch and
initialization evidence, source-count headroom, and native sealed compiler
builds. These changes support other kernels with the same instruction and
control patterns.

Each transformation has a finite constructor and a shared theorem. The
constructor checks its premises against the actual current program. The theorem
then gives candidate completion and the required output relation. Source
admission supplies the defined source steps used in this argument.
Each candidate runs the compiled premise checker. The Rocq transformation
theorem is shared across all accepted candidates.

For a GPU layout pass, arithmetic equality alone is insufficient. Its complete
proof also checks coverage of logical workers, private SSA values, scratch
addresses, publication events, barriers, progress, and final caller memory.
A physical worker can execute several logical workers. The proof must account
for all of them under the modeled legal schedules.

The resulting path is:

```text
source MLIR + caller contract
    -> checked source admission
    -> checked pass premises + shared transformation theorem
    -> complete candidate execution + source-relative output relation
    -> replay-bound MLIR and native build receipt
    -> concrete GPU validation and resident timing
```

Native tests check the compiled artifact on finite inputs. The universal
transformation claims concern the modeled program. Parsing, external lowering,
ABI correspondence, and target instruction conformance remain explicit
premises. Receipts bind artifacts and checks to the source and compiler version;
they do not supply a proof of LLVM, CUDA, or the GPU implementation.

## 3. Why the numerical contract was necessary

The ordered source and a fast reduction can return different values. A small
cancellation example makes this visible. With dequantized weights of 64, use
activations 512, 1/4096, and -512, then zero for later rows. The source adds
32768, 0.015625, and -32768 in FP32. Its FP16 output is 0.015625. The tested
vLLM paths return zero.

The user selected an FP16 accumulation accuracy profile as the default. This
sets the permitted output error. It does not require the selected kernel to
use FP16 carries. The registered parallel pass and final paired-decode recipe
use FP32 worker carries and a FP32 leader sum.

The [numerical contract](AWQ_GEMV_NUMERICAL_CONTRACT.md) defines a conservative
bound from the source's rounded FP16 terms. It uses their absolute-product sum
so that cancellation does not hide large intermediate magnitudes. A recurrence
adds local rounding error, underflow allowance, and final output conversion.
The complete-output theorem compares the candidate with the immutable original
source. Exact follow-up passes add zero error to this history.

The parallel pass checks a finite-value and magnitude guard. A failed guard
selects the original ordered computation. The fallback covers exceptional
values and inputs without the required headroom. The pass keeps the original
caller domain. The budget can be loose, particularly for long sums and strong
cancellation. For the documented 256-row cancellation case, its conservative
bound is about 8793, while the measured difference is 0.015625. The small
measured error therefore gives a much stronger result on that input than the
worst-case policy guarantees. Applications that need a tighter relation must
select a suitable profile or keep exact arithmetic.

The study also produced reviewed A100 contracts for FP16 MMA, FP32-accumulator
MMA, and packed FP16 arithmetic. The
[FP16 MMA envelope](A100_MMA_NUMERICAL_ENVELOPE.md) and
[FP32 MMA proposal](A100_FP32_MMA_NUMERICAL_ENVELOPE_PROPOSAL.md) state guarded
target conformance premises. Instruction-level bounds still need a complete
source-to-output argument. The separate
[MMA output policy](A100_MMA_NUMERICAL_ENVELOPE.md) handles a bound that
does not fit the default FP16 profile. The final selected recipe uses scalar
FP32 reduction and packed FP16 operations. It uses no native MMA pass.

The approved [packed FP16 contract](FP16_PACKED_ARITHMETIC_CONTRACT_PROPOSAL.md)
gives each `add.rn.f16x2` and `mul.rn.f16x2` lane its scalar FP16 result law.
The paired-decode pass reuses this contract. It introduces no new target or
numerical premise.

## 4. Optimization sequence and measured decisions

We first built a complete small kernel, then increased its dimensions. We
applied existing passes before adding new ones. Later experiments copied a
verified emitted program, changed its MLIR, checked it on concrete inputs,
and measured it. Useful experiments selected the next shared proof work.

Each table row below belongs to its linked matched study. Controls from
separate runs can have different load, clocks, versions, and timing variation.
The rows describe decisions within those studies. They are not one continuous
same-run speedup curve. All device times are microseconds.

### Ordered source, parallel reduction, and launch layout

| Study and shape K x N | Change | Candidate | Matched control | Decision |
| --- | --- | ---: | ---: | --- |
| [First complete source](../bench/problems/awq_gemv/reference_comparison/README.md), 256 x 16 | Map independent outputs, keep each row fold ordered | 10.280 | 139.080 serial | Establish the complete baseline |
| [Exact FMA](../bench/problems/awq_gemv/optimizations/exact_fma/REPORT.md), 256 x 16 | Fuse exact widened-half product and FP32 add | 10.112 | 10.432 mapped | Small useful exact rewrite |
| [Parallel reduction](../bench/problems/awq_gemv/optimizations/parallel_k/REPORT.md), 256 x 16 | Split row work across 128 lanes | 2.264 | See linked lane sweep | Faster small case under the FP16 policy; shared GPU |
| [Capacity extension](../bench/problems/awq_gemv/optimizations/capacity_parallel/REPORT.md), 4096 x 4096 | Use 128 reduction workers | 145.476 | 155.576 ordered | More workers alone give a small gain |
| [Workgroup coalescing](../bench/problems/awq_gemv/optimizations/coalesced_workgroups/REPORT.md), 4096 x 4096 | Use 32 workers per output and eight outputs per block | 36.644 | 145.664 prior 128-worker layout | Select the combined worker/layout recipe |
| [Ordered tiling](../bench/problems/awq_gemv/optimizations/ordered_tiling/REPORT.md), 4096 x 4096 | Group worker rows in order | 25.912 | 36.624 | Keep the tiled recipe |
| [Tile and hint follow-up](../bench/problems/awq_gemv/optimizations/unroll_followup/REPORT.md), 4096 x 4096 | Tile 16 with inner and leader hints | 24.712 | 33.624 without hints | Keep the combined hints |

The parallel reduction publishes each worker's FP32 partial and validity word
in owned shared memory. A barrier makes the complete set available to the
leader. The leader adds valid partials in lane order or runs the original
fallback. Workgroup coalescing places several independent output groups in
one physical block.

Ordered tiling keeps each worker's original row order. It exposes bounded
row groups to the native compiler and retains a cleanup loop for partial tiles.
The backend already reused scale and zero-point metadata within one tested
four-row group. The exact quotient-factoring pass produced identical PTX,
SASS, and cubin in that study. Its proof is reusable, but that particular
rewrite gave no native performance gain.

### Experiments that selected the later shared passes

All rows in this table use K=N=4096. The status describes the measured artifact
in that historical study. A later registered pass does not change an old
experimental receipt into a verified receipt.

| Experiment | Status | Candidate | Matched control | What we learned |
| --- | --- | ---: | ---: | --- |
| [Balanced partial join](../bench/problems/awq_gemv/optimizations/balanced_join/REPORT.md) | Verified | 25.776 | 24.712 | A tree join was slower for this layout |
| [Factor-two fusion](../bench/problems/awq_gemv/optimizations/packed_output_experimental/REPORT.md) | Experimental | 24.664 | 24.744 | Coarsening alone gave little benefit |
| [Scalar output tile 32](../bench/problems/awq_gemv/optimizations/manual_output_tiles/REPORT.md) | Experimental | 32.440 | 24.728 | A wider tile can hurt |
| [Paired multiplication](../bench/problems/awq_gemv/optimizations/manual_packed_arithmetic/REPORT.md) | Experimental | 29.776 | 24.736 | Packed arithmetic needs the right surrounding layout |
| [Sixteen-warp MMA split](../bench/problems/awq_gemv/optimizations/manual_mma/REPORT.md) | Experimental | 45.544 | 24.688 | The tested MMA schedule was slower |
| [Paired 32-worker partials](../bench/problems/awq_gemv/optimizations/manual_half2_fma/REPORT.md) | Experimental | 23.832 | 24.716 | Pairing gave a small gain in this form |
| [Wide tile with FP16 carries](../bench/problems/awq_gemv/optimizations/manual_half2_fma/REPORT.md) | Experimental | 17.896 | 24.712 | Promising, but it changes accumulation arithmetic |
| [Wide tile with FP32 carries](../bench/problems/awq_gemv/optimizations/manual_half2_fma/REPORT.md) | Experimental | 18.888 | 24.712 | Most of the gain survived with FP32 carries |
| [Generated row fusion before tiling](GENERATED_FUSION_BENCHMARK.md) | Experimental | 21.720 | 24.744 | Fuse the actual row work before adding wrapper loops |
| [Registered separate-scope fusion](VERIFIED_FUSION_BENCHMARK.md) | Verified | 37.084 | 24.752 | A complete proof alone does not reproduce a prototype's code |

The manual FP16-carry result remains experimental. The final verified result
uses a different arithmetic route. The earlier direct paired-decode prototype
also remains experimental under its original receipt. The new registered
paired-decode pipeline independently reaches about 18.46 microseconds.

Two composition details mattered. Tiling first introduced a wrapper loop, so
an early fusion attempt combined wrappers and left the row reductions separate.
Fusion before tiling exposed the paired row work. Private scopes then hid
adjacent scalar operations from packing. Common-scope readonly fusion gave
those operations one checked fresh namespace.

### Reconstruct the useful program through verified passes

The common-scope fusion proof gave a complete registered program. Untiled
fusion measured 38.884 microseconds. Adding ordered tile 16 brought the scalar
variant to 23.040 microseconds. Its matched earlier control took 24.728
microseconds. These values come from the
[current-prefix tiling study](validation/packed_output_tiles/current-prefix-tiling/README.md).

![Verified fused-stage tiling study](validation/packed_output_tiles/current-prefix-tiling/latency.svg)

This required a shared prepared-prefix consumer. It lifts a local exact loop
rewrite into the actual current GPU stage. It checks the retained suffix,
barrier, scratch declarations, signature, entry facts, and complete decoded
candidate. Precise capture facts recover the lane ranges inside fused scopes.
The same mechanism now supports other accepted local rewrites in these contexts.

Paired INT4 decode was the final useful addition. It replaces two separate
integer-to-FP16 decode results with a checked packed operation. The surrounding
tile is essential: the untiled paired recipe takes 51.304 microseconds in the
final matched run.

## 5. Shared passes and the proofs behind them

| Pass or shared component | Proof work and checks | Role in the selected recipe |
| --- | --- | --- |
| `loop.map_output_folds` | Disjoint outputs, retained ordered inner folds, complete launch, and caller observations | Initial exact baseline; reused from earlier kernel work |
| `floating.half-dot.fma` | Widened FP16 product exactness and one-round FP32 result agreement, with actual source coupling | Tested exact option; absent from the final recipe |
| `parallel-half-dot-fp16` | Actual source terms, guarded partial sums, barriers, output coverage, complete numerical bound, and exact fallback | Supplies the only nonzero numerical step |
| `gpu.coalesce_workgroups` | Logical block coverage, remapped identities and scratch, barrier generations, complete phase execution | Initial and final layout changes |
| `loop.unroll_hint` | Bounded advisory annotation and unchanged decoded execution | Leader hint and tiled-loop hint |
| Owned scalar and load rewrites | Actual operand independence, pending instruction simulation, event order, and complete launch transfer | Search tools; individual moves gave no selected final gain |
| `loop.tile_ordered` | Row coverage and order, typed carries, bounds, cleanup, and complete current-stage transport | Groups 16 worker iterations |
| Exact quotient factoring | Checked generated index identity, ranges, and local replacement theorem | Reusable pass; no native benefit in the measured case |
| Balanced partial join | Published partial correspondence, tree execution, complete output error bound, and fallback | Reusable numerical option; rejected on timing |
| `gpu.coarsen_participants` | Several logical member states per physical worker, member switching, source release coverage, and final caller memory | Assigns two logical members per physical worker |
| Readonly member fusion | Compatible loop controls, separate carries, readonly effects, delayed publications, arbitrary-prefix progress, and complete launch | Shared foundation for fusion |
| `loop.fuse_current_readonly_flat_members` | Checked fresh common scope, exact sequential source replay, complete prefix and whole-launch evidence | Exposes adjacent decode and multiply operations |
| `floating.pack_half2` | Independent strict FP16 lanes, equal scalar expansion, typed packed result, and approved per-lane native contract | Packs two scale multiplies; optional in the final tied variants |
| `integer.pack_int4_decode` | Actual load provenance, equal addresses, nibble masks, bit positions, exact FP16 decode, and emission rechecks | Removes separate decode conversions |
| Prepared-prefix and decoded-stage consumers | Candidate admission, completion, memory framing, and unchanged numerical history for accepted local edits | Connects tiling and packed macros to the registered GPU stage |

The large proof effort was concentrated in shared GPU execution infrastructure.
A local fusion lemma can return two correct values while leaving barrier
progress, peer writes, or output ownership unresolved. The full certificate
must retain completed, active, and pending logical members through each actual
candidate step. It must also connect the generated entry to the source-derived
execution facts. That work accounts for many separate proof checkpoints.

Arithmetic proofs were also substantial. They connect actual interpreter
bindings to FP16 terms, exact widened products, finite sums, rounded storage,
and a complete source-relative bound. The theorem cannot use a sample output
as its premise. It must establish the relation for every accepted caller.

These are one-time costs for the accepted transformation fragments. A new
kernel that matches a fragment supplies checked source facts. A kernel outside
that fragment can require a new generic rule or pass extension.

## 6. The final recipe and its emitted program

The selected build applies these registered requests in order:

```text
parallel-half-dot-fp16               lanes = 32
    gpu.coalesce_workgroups         groups = 8
    loop.unroll_hint                leader count = 32
    gpu.coarsen_participants         factor = 2
    loop.fuse_current_readonly_flat_members
    integer.pack_int4_decode        accepted adjacent conversion pair
    floating.pack_half2             accepted adjacent FP16 multiplies
    loop.tile_ordered               width = 16, stride = 32
    loop.unroll_hint                inner count = 16
    gpu.coalesce_workgroups         groups = 8
```

Sites come from the actual current emitted structure. The builder checks each
request and records accepted pass costs. Unsupported sites are refused.
The [build script](../bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py)
contains the complete public-API recipe.

After fusion, one physical worker has two independent logical output carries.
Their row calculations sit together. Tiling groups those calculations without
changing either carry's row order. The final launch has 64 blocks of 1024
threads and 16 KiB of shared memory per block.

The decode transformation has this scalar reference:

```text
low  = convert_i32_to_f16(((weight >> shift)      & 15)
                       - ((zero   >> shift)      & 15))
high = convert_i32_to_f16(((weight >> (shift+16)) & 15)
                       - ((zero   >> (shift+16)) & 15))
```

The source checker proves that both weight values come from the same load
address. It proves the corresponding property for zero points. It checks each
mask, the shift range, and the 16-bit separation. Typed affine facts and source
capture aliases justify these identities despite different SSA names.

The packed native sequence uses mask `0x000f000f`. Bit biases encode
`1024 + q` and `-1024 - z` in each FP16 lane. One `add.rn.f16x2` returns
`q - z` exactly. Every result is an integer from -15 through 15, so it fits
FP16 exactly. The scalar expansion retains the two original conversions.
The packed multiply can then apply each lane's original FP16 scale rounding.

These decode checks run during compilation. The pass adds no GPU address
branch. Later emission repeats the source-context checks, including copies
inside the tiled main and cleanup bodies. A shared readonly branch-fact join
handles the aliases introduced by later coalescing.

The [paired-decode guide](PAIRED_INT4_DECODE.md) gives theorem names and analysis
limits. The archived [candidate MLIR](validation/packed_output_tiles/paired-decode/paired-tiled/candidate.mlir.gz),
[parsed MLIR](validation/packed_output_tiles/paired-decode/paired-tiled/candidate.parsed.mlir.gz),
[PTX](validation/packed_output_tiles/paired-decode/paired-tiled/candidate.ptx.gz), and
[SASS](validation/packed_output_tiles/paired-decode/paired-tiled/candidate.sass.gz)
show the complete measured program.

## 7. Final matched benchmark

| Pipeline | Random input, us | Dyadic input, us |
| --- | ---: | ---: |
| Earlier parallel and coalesced control | 24.428 | 24.404 |
| Prior selected ordered tile 16 | 23.096 | 23.080 |
| Paired decode and packed multiply, untiled | 51.304 | 51.220 |
| Paired decode, packed multiply, tile 16 | **18.464** | **18.440** |
| Paired decode, scalar multiply, tile 16 | **18.464** | **18.440** |
| vLLM native AWQ, split 1 | 98.472 | 98.416 |
| vLLM native AWQ, split 8 | 19.448 | 19.332 |
| Marlin, default FP32 global reduction | 12.240 | 12.256 |
| Marlin, FP16 global reduction | 12.448 | 12.448 |

The tiled packed and tiled scalar variants have identical archived cubin and
SASS hashes in this build. Their equal timing therefore supplies no separate
benefit for packed scale multiplication in this recipe. Paired decode and
ordered tiling form the useful combined change.

The selected variant uses 44 registers per thread, 16 KiB shared memory, and
zero stack or local storage. The prior selected tile uses 50 registers.
The slow untiled paired variant uses only 32 registers. Register count alone
cannot explain the results. Hardware counters were unavailable on the host,
so the study makes no measured cache, stall, or bandwidth attribution.

### Timing scope

The final study uses GPU1 on `h100-host`, vLLM 0.30.0, and Torch 2.13.0+cu130.
Each median comes from 30 samples. Each sample times 128 resident calls in a
CUDA graph, then divides by 128. CUDA events include GPU execution and dispatch
between graph nodes. This is a resident graph interval, not Python call latency.

Compilation, proof checks, replay, transfers, static weight repacking,
workspace setup, caller checks, oracle comparisons, and graph construction are
outside timing. Runtime numerical guards and any executed fallback remain
inside the candidate GPU interval. The Marlin wrapper includes its normal
reduction and output kernels. The saved records include raw samples and GPU
conditions. Repeated calls use the same resident buffers. This study does not
measure cold-cache execution or a sequence of different model layers.

A temporary process-local timing gate waited for the extended validation to
finish before the first timing event. It restored the original CUDA-event
method before recording the event. The [gate record](validation/packed_output_tiles/paired-decode/timing-gate.json.gz)
and wrapper are archived. The later selected cleanup test started after timing
finished. GPU correctness work did not overlap the timed samples.

The two input families test finite random rounding and exact dyadic behavior.
All four compared compiler variants match the earlier control's output bits
on both families. The random result can differ from the immutable serial
source by 0.0625 and passes its per-output FP16 budget. The dyadic result is
exact. External baselines have finite diagnostics and no compiler certificate.

## 8. Validation and evidence coverage

The paired-decode implementation checkpoint is `7d24dca7`. Its archived checks
have the following results. The later merge checks are recorded separately
so that benchmark evidence stays bound to its tested source snapshot.

| Check | Result |
| --- | --- |
| Production Rocq build | Pass |
| Native and bytecode sealed builds | Pass |
| Full strict assumption audit | 11,729 entries, zero axioms |
| Reviewed numerical dependency sets | All 430 match the reviewed sets |
| Paired-decode component audit | 389 entries, zero axioms |
| New model examples | 21 pass |
| Affected public API tests | 33 pass: six paired decode, five packed arithmetic, 22 tiling and fusion |
| Backend agreement | Identical emitted and replayed MLIR through pairing, packing, tiling, and coalescing |
| Source identity | 1,489 model source hashes and 1,606 model/runtime/test hashes checked |
| Protected paths, admitted-proof scan, extraction policy | Pass |

The strict audit and numerical dependency audit have different scopes. Zero
axioms applies to the strict entries. Numerical definitions keep their exact
reviewed Flocq and classical dependency sets. The report does not claim that
the entire numerical library or native target has zero assumptions.

Native coverage differs by candidate:

| Candidate | Native coverage at this checkpoint |
| --- | --- |
| Untiled paired decode and packed multiply | All 11 extended caller cases |
| Selected tiled paired decode and packed multiply | Both full timing fixtures, plus a 129-row cleanup-only case with uninitialized output |
| Tiled paired decode and scalar multiply | Both full timing fixtures |
| Prior selected tiled control | Both fixtures here; its earlier study has the extended checks |

The 11 extended cases cover full dyadic input, nonzero coverage, empty reduction,
inactive output, group boundaries, uninitialized output, exact fallback,
exceptional fallback, random finite values, all 65,536 FP16 scale encodings,
and signed-zero/subnormal scales. The selected 129-row case forces the cleanup
path because each 32-lane worker has fewer than 16 iterations. The full-length
timing inputs exercise the main tiled path.

Every final comparison checks all 4096 outputs and allocation guards. These
finite checks supplement the generic proofs. They do not turn the selected
candidate's three native cases into an exhaustive domain test.

The [76-artifact evidence index](validation/packed_output_tiles/paired-decode/evidence.json)
contains source manifests, receipts, MLIR, native code, raw timings, validation
results, scripts, and logs. Uncompressed file hashes were checked against the
index. Earlier checkpoints remain in
[the packed-output validation tree](validation/packed_output_tiles/).

### Integration with current main

The source integration commit is `d98ecd6f`. The combined
production proof build and both sealed compiler builds pass. All 11,736 strict
entries and ten separate division entries close with zero axioms. All 437
numerical constants match their exact reviewed dependency sets. The increase
from the benchmark checkpoint includes main's existing FP32 division work.
Both parents' earlier audit entries and dependency allowances are retained.

All 38 affected API tests and the paired-decode, current-stage tiling, and strict
division formal regressions pass. Both sealed backends emit and replay identical
MLIR for the composed fixture. Its hash matches the earlier fixture. Integrity,
admitted-proof, extraction, and final build-freshness checks pass. The
[main-integration record](validation/packed_output_tiles/main-integration/README.md)
saves the logs and compares 2212 source files with the tested copy.

These are merge-time compiler and proof checks. GPU measurements remain bound
to the original benchmark snapshot and receipts. No new GPU timing is claimed
for the integration commit.

## 9. Cost of the work

The repository records kernel latency and several compiler and validation
intervals. It does not contain a reliable aggregate of human or agent proof
authoring hours. Commit counts and elapsed conversation time cannot supply
that measurement. Several phases also ran with shared GPU load or waited for
machine access.

| Recorded host work | Observed cost | Scope |
| --- | ---: | --- |
| Initial small modeled validation | 3.90 minutes | Two complete modeled validation stages |
| Initial small native validation | 21.19 minutes | Two native validation stages with receipt and comparison work |
| Final untiled paired recipe | 100.3 s requests; 227.3 s build/replay | Excludes some intake and search emission |
| Final tiled paired and packed recipe | 186.4 s requests; 513.5 s build/replay | Same recorded categories |
| Final tiled paired and scalar recipe | 230.8 s requests; 517.9 s build/replay | Same recorded categories |
| Fresh caller checks in the final macro pipeline | About 145 to 214 s per call | Reconstructed checked prefix and fresh caller evidence |
| Final full strict and numerical audit | About 25 minutes of CPU work | Audit run, not proof authoring |

The last three recipe rows sum the recorded checked pass requests separately
from native build, replay, and resource checks. They are not complete end-to-end
wall times. None of these host intervals is included in the GPU latency.

The main proof cost came from complete GPU execution adapters. Coarsening and
fusion needed logical-member state, actual source histories, publication
queues, barrier release, progress, and complete output framing. Local arithmetic
and loop equalities were only part of that work. Current-stage composition
then needed a general prepared-prefix consumer. Paired decode added a generic
source-fact analyzer and proof that its native operands match actual source
loads and conversions.

The current command-line interface repeats static checked-prefix work for
fresh caller and resource requests. A persistent sealed session or batched
caller interface could cut this cost. Each caller would still need fresh
contract and initialization checks. This is a recorded follow-up idea. No
further implementation is part of this stopping checkpoint.

## 10. Reuse from earlier kernels and comparison with AWQ dequantization

The earlier maximum-reduction and ReLU work supplied source sessions, typed
loop admission, complete launches, mapping, replay, native receipts, and the
benchmark path. The small GEMV baseline immediately reused output-fold mapping.

Standalone AWQ dequantization supplied FP16 arithmetic and integer-conversion
support, grouped output ownership, scheduling, index preparation, packet
transport, and scalable caller-evidence handling. GEMV reused these foundations
and extended them for mixed-precision folds, numerical reductions, and logical
worker composition.

| Study | Output | Representative selected result | Main shared additions |
| --- | --- | --- | --- |
| [Standalone AWQ dequantization](AWQ_OPTIMIZATION_REPORT.md) | All 4096 x 4096 FP16 matrix elements | 31.512 us versus 30.680 us matched vLLM; control 133.760 us | Grouped mapping, scheduling, index rewriting, guarded FP16 packets, caller-evidence reuse |
| First complete GEMV | 16 FP16 sums from 256 rows | 10.280 us mapped versus 139.080 us serial | Conversion/range intake and ordered arithmetic observations |
| Final wide GEMV | 4096 FP16 sums from 4096 rows | 18.464 us versus 12.240 us matched Marlin | Guarded numerical reduction, launch composition, ordered tiling, fusion, packed arithmetic, checked paired decode |

These are different computations and runs. Their absolute latencies do not
measure the same work. The common result is a larger reusable compiler library.
The dequantization study mainly moved independent output bytes. GEMV also had
to account for reduction order, error budgets, scratch communication, barriers,
and several logical outputs per physical worker.

## 11. What we learned and what remains open

The source program and its contract can remain the stable behavior reference
through a substantial optimization search. Kernels can supply finite requests
while the heavy correctness arguments stay in shared passes and admission rules.

Performance depends on pass composition. Coarsening alone was slow. Fusion
needed the actual row loop. Packing needed exposed adjacent operations. Ordered
tiling needed to work inside the current fused GPU stage. The final result came
from this combination, and individual instruction counts did not predict it.

The measure-first path was useful. It rejected wider scalar tiles, a balanced
join, and the tested MMA schedule for this case. It also showed that a fast
FP32-carry layout was possible before we completed its general proof adapters.
The [experimental workflow](EXPERIMENTAL_BENCHMARKING.md) keeps those artifacts
clearly marked until registered passes reconstruct a checked program.

The paired-decode study reduced the gap to Marlin from about two times to
1.51 times. It did not close the gap. We have no hardware-counter evidence
that assigns the remaining time to a specific cache, instruction, or scheduling
bottleneck. The best manual FP16-carry prototype also has a different numerical
proof obligation from the selected recipe.

The shared passes still accept bounded source fragments. Common-scope fusion
currently handles two compatible readonly primitive chains. The prepared-prefix
context supports sequences and void conditional scopes; an enclosing carried
loop needs another shared rule. Paired decode currently checks one-dimensional
Index64 launches and 32-bit loaded words. Its conservative affine rules can
refuse valid layouts that need stronger arithmetic reasoning.

A later study could expand the shape set, tighten numerical bounds, reduce
host replay cost, or test new layouts and native MMA schedules before choosing
proof work. Those are open directions. This checkpoint ends after integration
into main and documentation of the tested result.

## 12. File map and reproduction

| Purpose | Location |
| --- | --- |
| Small source, caller contract, oracle, and original records | [AWQ GEMV package](../bench/problems/awq_gemv/README.md) |
| Wider source generator and input families | [wide_parallel/suite.py](../bench/problems/awq_gemv/optimizations/wide_parallel/suite.py) |
| Selected public-API build | [generated_fusion/build_verified.py](../bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py) |
| Extended native validator | [generated_fusion/validate_verified.py](../bench/problems/awq_gemv/optimizations/generated_fusion/validate_verified.py) |
| Matched vLLM and Marlin harness | [shared_rewrites/benchmark_sota.py](../bench/problems/awq_gemv/optimizations/shared_rewrites/benchmark_sota.py) |
| Source coupling and numerical trace proofs | [source guide](HALF_DOT_SOURCE_COUPLING.md), [trace guide](HALF_DOT_NUMERICAL_TRACES.md), [complete output law](../src/numerics/output/OriginalParallelNumericalRefinement.v) |
| Coarsened worker execution | [coarsening guide](COARSENED_PARTICIPANTS.md), [CoarsenedTraceSimulation.v](../src/analyses/coarsen/CoarsenedTraceSimulation.v) |
| Fusion and complete launch | [fusion guide](READONLY_SCOPE_FUSION.md), [FusedCompleteLaunch.v](../src/forms/fuse_readonly_members/FusedCompleteLaunch.v), [FlatFusionCompleteLaunch.v](../src/forms/fuse_readonly_flat_members/FlatFusionCompleteLaunch.v) |
| Local rewrites in prepared GPU stages | [reuse guide](LOCAL_REWRITE_REUSE.md) |
| Packed arithmetic | [integration guide](PACKED_ARITHMETIC_INTEGRATION.md), [floating_half2](../src/forms/floating_half2/README.md) |
| Paired INT4 source analysis and theorem map | [paired guide](PAIRED_INT4_DECODE.md), [integer_int4_pair](../src/forms/integer_int4_pair/README.md) |
| Latest raw evidence and graph source | [paired-decode evidence](validation/packed_output_tiles/paired-decode/README.md), [plot.py](validation/packed_output_tiles/paired-decode/plot.py) |
| Historical experiments and original artifacts | [optimization directories](../bench/problems/awq_gemv/optimizations/) |
| Verification and benchmark results | [status ledger](project/results.md) |

On a configured A100 host, run from the repository root:

```sh
make proof
python3 src/extract/build_public.py --backend native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 \
  bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-paired --flat-scopes --pack-int4 --pack-half2 --tile
```

Omit `--pack-half2` to build the tied scalar-multiply variant. Omit `--tile`
to reproduce the slow untiled composition. New builds create new local receipts;
the archived receipts retain their original source snapshot and isolated paths.
Use the validator and matched harness with those fresh build paths.

To regenerate the final latency graph from its saved samples:

```sh
python3 docs/validation/packed_output_tiles/paired-decode/plot.py
```

The graph script requires Matplotlib. It reads the archived completed timing
record and does not rerun GPU measurements.
