# KernelBench Level 2 GEMM and GroupNorm (#37, #88 and #94)

| Kernel | Linear shape (M, K, N) | Pinned Model after the linear | Group width |
|---|---|---|---:|
| #37 | 32768 × 1024 × 4096 | Swish → learned per-channel add → affine GroupNorm | 64 |
| #88 | 1024 × 8192 × 8192 | Affine GroupNorm → swish → learned per-channel multiply → swish | 32 |
| #94 | 1024 × 8192 × 8192 | Learned per-channel add → Hardtanh [-1, 1] → Mish → affine GroupNorm | 32 |

#37 uses the registered split-TF32 contraction from #505. #88 and #94 split
K into four slices of 2048 terms using #457's partials and ordered join. The
partials read the original `X[M,K]` and Linear weight `W[N,K]` directly.
Workspace row `q*M+i` uses `X[i,q*2048+k]` and `W[c,q*2048+k]` for `k` below
2048. The existing indexed split-K envelope covers those slices and the
exact FP32 join.

#88's first 8192-term accumulation missed eager allclose on 534 outputs. The
PyTorch tail on those linear words missed on 536. The independent tail on eager
linear words and the PyTorch tail on FP64-computed linear words cast to FP32
both passed. Four shorter slices pass the original gate, including the join
in the measured pipeline.
Precision diagnostic

The preactivation stage first adds the original linear bias and then applies any
operations before GroupNorm. A mapped output fold computes both shifted moments
in one pass for each contiguous group. It publishes a mean and a denominator.
The final flat stage applies normalization, the pinned affine weights, and any
remaining activation. Both flat stages use `loop.parallelize` and
`loop.vectorize [4]`. The stats fold uses checked read-only index narrowing,
unrolling, and `loop.map_output_folds`.

## A100 strict FP32 route, fused epilogue (#37)

`experiment.py --problem 37 --split-grid 0 --fused-epilogue --stats-lanes 1024 64 32 1` removes the `pre` stage and the `z`
buffer. `stats` and `out` recompute `gemm + bias`, swish and `+ extra` per element from `gemm`, `bias` and `extra`: the same
operations in the same order as `pre`, so every `z` word is bitwise the one `pre` wrote and the fold order is unchanged
(no new proof; the existing independent trace, the `l2gn37_original` certificate and the proved bound 79 apply unchanged;
`z` is no longer compared, being a trace-only word). `--stats-lanes G T R C` maps `stats` with the registered
`loop.map_output_folds_lanes`: 32 rows per warp, so the per-element `bias`/`extra` loads are warp-uniform (one L1 wavefront
instead of 32). Without it, the recomputed loads made `stats` 2.97 ms; with it 1.20 ms. (`group_stats` already accepted a
chain; its column index used the group width instead of N, fixed here.) Default (non-fused) records are unchanged.

Stages (ms): gemm 15.6, stats 1.20, out 0.77 (was gemm 15.6, pre 0.68, stats 1.00, out 0.67). Correctness: full checks at
1024 rows are bitwise equal to the trace with the certificate; the accepted run at the original shape compares with eager at
1e-4 (the proved bound 79 exceeds the tolerance, so acceptance runs the eager allclose: 0 violations, max |diff| 1.26e-5 and
1.17e-5). Ratios (torch / KCert, events / graph), compiler built from this commit:

| Seed | vs eager | vs compile |
|---:|---:|---:|
| 20261026 | 1.167 / 1.160 | 0.962 / 0.945 |
| 20261154 | 1.159 / 1.156 | 0.955 / 0.942 |

A win against eager; against compile it is within 0.95 in events but 0.942-0.945 in graph replay (before: 0.92-0.96), so not
yet parity. `stats` is bound by L1 wavefronts: every thread folds its own 64-word group with scalar loads (ncu: L1/TEX 98 %,
DRAM 8 %), 32 sectors per load instruction. Getting to torch.compile's 0.35 ms needs 16-byte FP32 loads in the ordered fold
(no registered FP32 vector-load pass exists) or a different fold order (a new error-bound proof); neither is done here.

### Chunked stats fold (A100 #37, opt-in)

`--fused-epilogue --stats-chunk 8 --stats-chunk-lanes 8192 16 4 32` replaces the serial per-group moment fold by a tree:
`stats_partial` folds each 8-word chunk (both shifted moments, increasing order from +0) with adjacent lanes on adjacent
chunks (`loop.map_output_folds_lanes`), `stats` folds the 8 chunk sums in order from +0 and finishes as before. This
reorders the moment sums, so `mean`/`denom` differ bitwise from the serial fold; the trace (`trace.py`, `spec.stats_chunk`)
follows the new order and is compared bitwise. Error bound: `spec/numerics/PolicyMoments.v` takes the sums only as the premises
`|t1 - sum d| <= A1`, `|t2 - sum q| <= A2` "by any tree of folds" (`policy_relative_fold_error`, level by level:
`A = ((1+u)^L - 1) sum`, `L` the additions on a leaf-to-root path). Here `L = 8 + 8 = 16 <= 64`, so the existing `A1`, `A2`
(gamma of the group size) still hold, `l2gn37_original` applies unchanged and the proved bound 79 is unchanged; the certificate
checks both premises on the run's words. No `.v` or trusted file changes. Ceilings (stats ms): serial lanes 1.20; chunk 8 0.84 + 0.25
(chunk 16: 1.50 + 0.17; chunk 4: 0.69 + 0.33). 16-byte FP32 loads (route a) were not built: by the L1-wavefront count they
reach about the chunk-4 layout without the partial traffic, but need a new printer and proof.

| Seed | vs eager events / graph | vs compile events / graph |
|---:|---:|---:|
| 20261026 | 1.186 / 1.173 | 0.987 / 0.954 |
| 20261154 | 1.182 / 1.170 | 0.982 / 0.953 |

Every ratio is at least 0.95 (parity) against compile and above 1 against eager.

## GH200 fused GroupNorm for #37

On Vista, Inductor's compiled #37 calls cuBLAS and then two Triton kernels. Both Triton kernels compute the
Swish and bias prefix from the GEMM output. KCert can use the same recomputation with either ordered FP32 GEMM
or wide TF32 WGMMA. Its chunked GroupNorm uses the verified shifted-moments stages and the existing independent trace.
It removes the 512 MiB activation buffer and uses 128 MiB for partial sums.

| GEMM | KCert control (ms) | KCert fused (ms) | Control / fused | Fused vs eager | Fused vs compile |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordered FP32 | 6.82–6.86 | 6.60–6.61 | 1.032–1.037× | 1.252× | 0.889× |
| Wide TF32 | 2.76–2.79 | 2.58–2.59 | 1.072–1.080× | 1.378× | 0.453× |

Ranges cover device events and CUDA graphs on seeds 20261026 and 20261154. The final two columns give the
lowest same-setting torch / KCert ratio across all four comparisons. All eight original-shape runs passed
fresh-process replay and full checks, including the tight eager comparison. Both arms used the Vista native
compiler with SHA-256 prefix `503440b2e4f4` from `d121aa771`.
Per-run medians and record hashes

To reproduce, run `experiment.py --problem 37 --full-checks --graph-timing` for each seed with the pinned
Level 2 upstream directory and a distinct output directory. Select `--fp32 --fp32-tile 128 128 8 64 64 4 2`
for PyTorch default or `--tf32-wide --torch-tf32` for TF32 on. Add
`--fused-epilogue --stats-chunk 8 --stats-chunk-lanes 8192 16 4 32` for the fused arm.

## Original-shape results

All three are measured wins, certified to proved bounds.

| L2 | Seed | KDSL ms | Eager ms | Compile ms | Speedup events / graph | Bound / tolerance | Error / tolerance |
|---|---:|---:|---:|---:|---:|---:|---:|
| 37 | 20261026 | 11.9132 | 20.2947 | 16.7296 | 1.404 / 1.387 | 79.01 | 0.163 |
| 37 | 20261154 | 11.9245 | 20.3525 | 16.8008 | 1.409 / 1.380 | 78.65 | 0.168 |
| 88 | 20261026 | 5.1492 | 9.1674 | 8.8791 | 1.724 / 1.676 | 77214.75 | 0.565 |
| 88 | 20261154 | 5.1820 | 9.2257 | 8.9385 | 1.725 / 1.683 | 65066.28 | 0.501 |
| 94 | 20261026 | 5.1579 | 9.0563 | 8.8934 | 1.724 / 1.675 | 2633.57 | 0.474 |
| 94 | 20261154 | 5.2009 | 9.1366 | 8.9626 | 1.723 / 1.677 | 2749.56 | 0.512 |

Each speedup uses the faster pinned eager or warmed fullgraph compile median
in the same scope. Each seed runs in a fresh process on A100 80GB PCIe GPU 1
under `/tmp/kcert-gpu.lock`. Both scopes use two rounds of twenty
interleaved samples after five warmups. Every output passes pinned eager
`allclose(atol=1e-4, rtol=1e-4)` and its proved bound against the original real
Model. The deterministic bounds are wider than the evaluator tolerance.
Original records and schedules

## Proof and validation

The forward proofs start from the existing split-TF32 guarded contraction
bound and its A100 MMA conformance premise. They carry the linear bias and
each learned operand through the Model's actual order of operations. The
shifted moments, normalized word and group
perturbation use the #508 normalization lemmas. The reference uses the Model's
real epsilon `1/100000`, with a separate error term for the source's nearest
FP32 epsilon. The FP64 certificate checks finite operands, arithmetic headroom,
both ordered fold envelopes, positive shifted variance, and every output's
composed bound. The source-to-word links are checked independently bitwise.
[Proof](../../../../src/policies/kernelbench_l2_gemm_groupnorm/ChainPolicy.v) · Certificate · Independent word trace

The original checks cover every input and parameter, every output and
workspace, inactive words, guards, full/17-row/zero callers, poisoned CUDA
replay, and a full post-timing check. The direct GEMM is checked against the
split-MMA ideal envelope. For split-K, the envelope is checked on every partial
word and the ordered join is checked bitwise. The 17-row split-K calls compute
all partials and publish the first 17 joined rows and tails. Small native callers also check the
ordered split source words and native envelope with the exact integer oracle.

The 27 modeled callers agree byte for byte with their untransformed source
pipelines and match the independent words. All three pipeline artifacts replay
in fresh processes. The 27 native callers pass in each of plain, memcheck,
racecheck and synccheck modes, with zero errors or race warnings. Nine valid
original-capacity callers are accepted and twenty inconsistent or out-of-
capacity callers are refused. The exact audit covers the 28 new declarations,
3,100 numerical constants, the strict and division proofs, and 62 hardware
results. Static checks and all 50 existing Level 2 tests pass.
Evidence manifest

The compiler proof-source identity is `f3b52924568fb7d1969ab93705e3e75080302c5ff747d4432ee7f38af85ceaf3` and the executable SHA-256
is `9ae9d3753a49cddd88da873e1a2d61ddd9fdaefe8db457b4b27ed75796e2bad4`. The evidence retains the pinned upstream hashes, source,
contract, witness and schedule fixtures, receipt-bound builds, replay artifacts,
raw samples, native inspections and proof-audit records.

## Reproduce

Fetch the pinned upstream files at `423217d9fda91e0c2d67e4a43bf62f96f6d104f1`
and build the proofs with the pinned toolchain. The original records give the
selected options for each confirmation.

```sh
make -j8 proof
python3 extract/build_public.py --backend native --destination OUT/compiler
export KCERT_SOURCE_CORE=OUT/compiler/public-native/source_core
export CUDA_VISIBLE_DEVICES=1
PY=/path/to/torch-enabled/python
$PY bench/problems/kernelbench_l2_gemm_groupnorm/small.py --problem 88 --slices 4 --output OUT/modeled88
$PY bench/problems/kernelbench_l2_gemm_groupnorm/small.py --problem 88 --slices 4 --native --output OUT/native88
$PY -I -B bench/problems/kernelbench_l2_gemm_groupnorm/experiment.py --problem 88 --slices 4 \
  --upstream UPSTREAM_DIR --seed 20261026 --graph-timing --label original --output OUT/original88
```

Repeat for #94 and seed 20261154. Use `--slices 1` for #37. `small.py --callers` checks
original-capacity boundaries. Run each sanitizer with `--launch-timeout 120`,
`--error-exitcode 86` and `--reuse-native OUT/native88` in a separate directory.

## Strict FP32 GEMM route (`--fp32`, `--fp32-tile`)

Opt-in route for the PyTorch-default evaluation cell, where every GEMM of a plan must be strict FP32 (no TF32, no
split-TF32). `--fp32` (default tile `128 128 16 32 64 4 2`, the A100 tile) or `--fp32-tile BM BN BK WM WN LM BLOCKS`
replaces the split-TF32 contraction by the one ordered-FP32 GEMM of `contraction.ordered_fp32_tiles`, the stage
`kernelbench_l2_gemm` builds for its 30 chains ([routes](../common/fp32_route.py)). For #88 and #94 the split-K partials and their join are dropped as well: ordered FP32 forbids reassociating K, so the route is the unsplit GEMM (`--slices` must stay 1). The `pre`, `stats` and `out` stages and the `gemm` buffer layout are unchanged.
Without either flag the runner builds exactly the pipeline described above (pinned by
`test/local/test_l2_fp32_gemm_routes.py`). The older `--split-grid 0` spelling still selects the same ordered stage.

Checks on this route (at least those of the split route): the published GEMM words bitwise against the independent C++
ordered-FMA oracle (`kernelbench_l2_gemm/oracle.py`; one fma per increasing K from +0), every later word bitwise against
the package's independent trace over the observed GEMM words, the FP64 certificate (ordered contraction envelope),
and the pinned allclose against eager. Full-size native runs use `--full-checks` (all activities, guards, poisoned
graph replay, post-timing checks).

```sh
PY=/path/to/torch-enabled/python
CUDA_VISIBLE_DEVICES=1 $PY -I -B bench/problems/kernelbench_l2_gemm_groupnorm/experiment.py \
  --problem 37 --upstream UPSTREAM --seed 20261026 --graph-timing --full-checks \
  --fp32-tile 128 128 8 64 64 4 2 --output OUT/37-fp32
```

Repeat for 88 and 94 and seed 20261154. `--fused-epilogue` (#37) composes with the route.

### GH200 centered warp tail and Hopper GEMM variants

For #37, `--warp-epilogue 4 --warp-lanes 16 --warp-reciprocal --warp-hardware-swish` combines linear bias, Swish,
the learned bias, and affine GroupNorm in one stage. The stage uses `loop.warp_row_layernorm` for the centered mean
and variance. Full checks validate the hardware Swish interval, repeat GEMM and tail outputs bitwise across scopes,
and check the pinned eager comparison. Use `--fp32 --fp32-tile 128 128 8 32 64 4 2` for the ordered contraction.

For #88 and #94, `--warp-epilogue 4 --warp-lanes 32` assigns one warp to each
32-element GroupNorm group and uses the checked centered reduction with five
shuffle steps per moment. The #94 Add, Hardtanh and Mish prologue remains in
the normalization stage. The #88 Swish, multiply and Swish sequence reads the
affine words in its original pointwise order. Full checks compare both
routes bitwise to the warp-tree source, and compare the results against the
shifted source and pinned eager model.

Use `--tf32-wide --torch-tf32` for the one-product Hopper contraction. `--wide-variant` selects its GEMM schedule:

| Variant | WGMMA output width | Weight load | Output store |
| --- | ---: | --- | --- |
| `wide` | 256 | CTA-local TMA | Generic |
| `wide-n128` | 128 | CTA-local TMA | Generic |
| `wide-n128-multicast` | 128 | 2-CTA TMA multicast | Generic |
| `wide-n128-store` | 128 | CTA-local TMA | Rank-3 TMA bulk store |
| `wide-n128-multicast-store` | 128 | 2-CTA TMA multicast | Rank-3 TMA bulk store |

Use `--gemm-vector-stores` for aligned generic stores and `--tf32-grid 264` for a matched grid. The multicast schedule
pads the last row tile to a whole pair, zero-fills inactive A rows, and guards inactive output. All variants keep the software
TF32 RNA path. The load and store protocols use the existing hardware hypotheses in [TARGET_PROFILES](../../../../docs/TARGET_PROFILES.md).
The width-256 aligned store option remained the fastest checked WGMMA route in the Vista trials.

### Source-bound #37 Hopper kernels

The two #37 runners retain the original source pair, replay its admitted schedules,
and check the original allocation roles and active extent before loading the pinned
cubin. Use the Vista `h100@v0` environment with the native sealed compiler and the
pinned KernelBench checkout.

```bash
python3 -m bench.problems.kernelbench_l2_gemm_groupnorm.hopper_experiment \
  --upstream "$KCERT_KERNELBENCH/KernelBench/level2" --output outputs/gh200-l2-37/tf32
python3 -m bench.problems.kernelbench_l2_gemm_groupnorm.hopper_vector \
  --upstream "$KCERT_KERNELBENCH/KernelBench/level2" --output outputs/gh200-l2-37/fp32
```

The TF32 route rounds the original input and weight independently to TF32 RNA
on every invocation. The next launch uses a four-stage m64n128k8 ring, two-CTA
weight multicast, and rank-three output stores. Bias, Swish, extra bias, centered
GroupNorm and affine output stay in registers. The strict FP32 route retains the
ordered contraction and runs a standalone four-column-per-lane GroupNorm tail.
Each recipe measures both complete launches against eager and warmed
`torch.compile(fullgraph=True)` in interleaved CUDA-event and CUDA-graph windows.

The GroupNorm recipes use the scoped non-FTZ division and reciprocal-square-root
operations documented in [TARGET_PROFILES](../../../../docs/TARGET_PROFILES.md).
The numerical bounds take finite headroom, local reduction budgets, and explicit
device conformance as hypotheses. The source layout, argument and active extent
checks, and rank-three output clipping are independent of those numerical
hypotheses. Vista traces checked the operation domains on the full measured runs.

| GH200 precision | Seed | CUDA event speedup | CUDA graph speedup |
| --- | ---: | ---: | ---: |
| TF32 | 20261026 | 1.01795× | 1.01466× |
| TF32 | 20261154 | 1.01980× | 1.01123× |
| Strict FP32 contraction | 20261026 | 1.00281× | 1.00138× |
| Strict FP32 contraction | 20261154 | 1.00264× | 1.00159× |

These CUDA 12.3.107 measurements use the faster of eager and warmed Torch in
each timing window. Both seeds in both modes passed all 134,217,728 outputs
at `atol=rtol=1e-4` and preserved the inactive suffix for 129-row and zero-row
callers. The TF32 measurements include both RNA conversions on every call.
The strict repeat matched the standalone CUDA tail bitwise.

The instrumented Vista runs measured maximum division numerator magnitude
below 2.022, denominator range 1.1325–6.5194, and reciprocal-square-root input
range 0.5925–1.8025 across both modes. The probes instrumented the emitted
PTX outside the timing windows and returned bitwise-identical outputs. These
are measured input bounds for the two benchmark seeds. The numerical lemmas
use these ranges to derive ordinary FP32 headroom and both sets of pair-leaf
errors across every live group. The source certificate composes the centered
GroupNorm error with the original transposed dot product, the four-lane
publication through the bulk store, and the sixteen-lane vector output.
It explicitly takes the existing Hopper exponential and the scoped division
and reciprocal-square-root premises. The TF32 publication retains the
existing WGMMA, multicast and bulk-store premises.

The untimed fixture probe also compares every original contraction word with
an enclosure of the original dot product. It splits dyadic operands so the
binary64 products and their sums are exact, then includes the operand grid
and recombination roundoff. The instrumented runs preserved every timed
output word. The rational evaluation gives these uniform absolute bounds
against the real source model with the source epsilon word.

| GH200 precision | Seed | Contraction error bound | Output error bound |
| --- | ---: | ---: | ---: |
| TF32 | 20261026 | 0.00051506 | 0.29492 |
| TF32 | 20261154 | 0.00049723 | 0.28816 |
| Strict FP32 contraction | 20261026 | 0.000005190 | 0.011041 |
| Strict FP32 contraction | 20261154 | 0.000005126 | 0.010949 |

The conservative real-model bounds and the measured Torch tolerance are
different comparisons. The direct Torch comparisons above pass at 1e-4.
Run `hopper_fixture_probe.py --dot-reference` with the benchmark build
receipts and `hopper_fixture_bound.py` on the two probe reports to reproduce
the numerical evaluation.

## Retained shifted-moment tail

The opt-in retained tail matches the existing #37, #88, or #94 preactivation,
shifted-moment, and output sources with their exact contracts and caller
bindings. It keeps each group's preactivation SSA words, accumulates both
shifted moments in their original FP32 order, and publishes the original
normalization, affine map, and postactivation through one launch. A checked
`loop.output-group` mapping gives one complete contiguous group to each lane.

The shape is given by rows, columns and groups per row. Groups must divide
the columns, have 2–128 words, and fit the flat signed-32-bit extent. The
caller adapter requires the original row and word counts to agree. It
converts them into a whole-group prefix. The original staged path remains
available. Binder · [Exact arithmetic and ownership proof](../../../../src/policies/kernelbench_l2_gemm_groupnorm/Persistent.v)

The modeled canaries use a two-group #88 source with a fused Swish chain
and a single-group #94 source with a Hardtanh/Mish prefix. Both compare
output words with the existing independent FP32 trace and exercise zero,
partial, and full row prefixes, inactive bytes, and output alias rejection.

Both modeled shapes also ran on Vista GH200 at two pointer residues. All
1,664 active output words matched the independent FP32 trace bitwise, and
inputs, inactive output, and external guards remained unchanged.
Native receipt

```sh
python3 -B test/native/check_persistent_groupnorm.py --output "$OUT/retained-groupnorm"
```

The ordinary workload experiment can select this tail with `--retained-grid`
and an optional `--retained-block`. It admits and replays the configured
GEMM prefix and retained source in the same pipeline. The activity check
couples its whole-group prefix to the GEMM's active rows. The experiment
compares GEMM and published output words with the existing source trace and
certificate. Full-shape H100 source replay covered all three problem profiles
with the ordered FP32 GEMM. The native receipt above covers the tail in
isolation.

```sh
python3 -B -m bench.problems.kernelbench_l2_gemm_groupnorm.experiment \
  --problem 88 --fp32-tile 128 128 8 64 64 4 2 --retained-grid 4096 \
  --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/retained-88"
```

## Cooperative #88 output continuation

`--warp-fuse-post` extends the checked `--warp-epilogue` for #88 with the
same Swish, learned channel multiply and Swish expressions as the separate
output stage. The warp stage reads `extra` at the same checked channel
index as the affine parameters. It stores the final word directly and
removes the 32 MiB private affine buffer and its continuation launch.
The original GEMM and the centered warp reductions are shared by both
routes. Prefix checks still require `norm_rows = gemm_rows * groups`.

At original capacity the public compiler admits and replays the complete
pipeline, including full, partial and inactive caller bindings. The small
modeled callers compare raw output words, including signed zero, infinities
and NaN, with the separate warp and output sources. Offline Hopper lowering
on ARM produces a 19-register kernel with zero stack, local and shared bytes.
Both original GH200 seeds passed full, partial and zero activity with the
same materialized direct-RNE producer. The fused tail reduced its graph median
from 76.048/76.496 µs to 59.504 µs on both seeds. The full graph dropped from
404.912/404.224 µs to 386.928/387.664 µs. Compiled Torch graph medians were
359.040/360.336 µs. The comparison separates resident tail, whole graph and
whole event scope and reports all three accuracy tiers.
Offline lowering · Matched native receipts

```sh
python3 -B -m bench.problems.kernelbench_l2_gemm_groupnorm.experiment \
  --problem 88 --fp32-tile 128 128 8 64 64 4 2 \
  --warp-epilogue 4 --warp-lanes 32 --warp-fuse-post --full-checks --graph-timing \
  --upstream "$KCERT_L2_UPSTREAM" --output "$OUT/warp-post-88"
```

## Contiguous four-word GroupNorm for #94

The packed tail retains the checked materialized RNE product. It applies
the original bias and extra additions, Hardtanh, Mish, centered variance,
square-root division, and channel affine. Four original groups occupy a
warp, with four consecutive values held by each of eight lanes per group.
The original butterfly offsets 16, 8 and 4 become lane exchanges with
offsets 4, 2 and 1 for each register. The remaining two levels combine
registers in their original operand order. The
[Rocq proof](../../../../src/analyses/warprow/PackedGroup32.v) checks the exact
tree, subgroup containment, CTA-uniform activity, and distinct aligned
words even at the channel wrap.

The source binder checks the scalar program and its surrounding producer,
the original channel indices, and six nonoverlapping 16-byte aligned
views. Full, partial and zero callers reproduce the same binding. The
existing striped eight-lane source folds different operands first. For
finite leaves `x[0]=0.5`, `x[8]=2^-25`, `x[16]=x[24]=-0.25` and all
others zero, the original tree returns `0x33000000` and the striped tree
returns `0x00000000`.

```sh
python3 -B -m bench.problems.kernelbench_l2_gemm_groupnorm.quad94 \
  --output "$OUT/quad94-preflight"
```

The CPU preflight verifies the original producer and scalar-tail cubins
byte for byte. The hardware runner takes this verified preflight with
`--prepared`, the original model directory with `--upstream`, and the
candidate digest with `--expected-packed-sha256`. That comparison checks
the original seed and parameter words, complete/partial/zero bitwise
outputs, allocation guards, the FP64 producer envelope, and captured
graphs before guard-free event and graph timing.

The Vista preflight assembled 16,384 CTAs of 128 threads. The fused
tail uses five 128-bit global loads, one 128-bit global store, 24
butterfly shuffle sites, 31 registers per thread, and zero stack,
local or shared memory. The scalar control uses 65,536 CTAs and 17
registers per thread. Both old cubins were reproduced byte for byte.
Exact preflight and archive identities

The original two seeds ran on Vista 1173768 with the same loaded RNE
producer. The packed and scalar arms agreed bitwise at full, 64-row and
zero activity. Inactive words, guards, parameter hashes, the producer
envelope, and all captured graphs passed. Admission and post-timing
checks ran outside both timing scopes.

| Seed | Scope, µs | Scalar warp | Packed | Faster matched Torch |
| --- | --- | ---: | ---: | ---: |
| 20261026 | Whole device events | 422.640 | 406.160 | 495.840 |
| 20261154 | Whole device events | 421.664 | 403.408 | 491.072 |
| 20261026 | Whole graph | 411.728 | 396.640 | 387.968 |
| 20261154 | Whole graph | 411.968 | 395.824 | 386.160 |
| 20261026 | Resident tail graph | 65.088 | 47.600 | |
| 20261154 | Resident tail graph | 64.912 | 46.352 | |

The packed whole-call score is `0.975585×` in its weakest cell, within
5% of the faster Torch call. The scalar control's weakest score is
`0.937354×`. Both seeds pass the tight and loose accuracy tiers. The
literal Torch TF32 tier passes seed `20261026`. On seed `20261154`,
the maximum error against eager FP32 exceeds Torch's by
`2.384186e-7` with zero loose violations.
Native checks, stage hashes, and separate timing scopes

### Original #88 post-affine continuation

`quad94 --problem 88` reuses the width-32 packed mapping with the original
materialized K4 product and a different source matcher. It adds the original
GEMM bias before the centered GroupNorm. After the normalized channel affine
it evaluates Swish, the original channel-wise multiplication, and Swish in
source order. The extra parameter has the checked per-channel index.
The source binder checks the software exponential and ordered division in
both Swish expressions. The comparison pins the archived scalar fused tail
and the common producer, alongside the packed tail from preflight.
