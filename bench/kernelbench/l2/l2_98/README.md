# KernelBench L2 #98 (class A1, #485)

[`98_Matmul_AvgPool_GELU_Scale_Max.py`](https://github.com/ScalingIntelligence/KernelBench/blob/423217d9fda91e0c2d67e4a43bf62f96f6d104f1/KernelBench/level2/98_Matmul_AvgPool_GELU_Scale_Max.py): `max_j (gelu(mean_16(x Wᵀ + b)) · 2)` over the 512 pooled positions of a row. GEMM 1024 × 8192 × 8192 (FP32 cuBLAS in eager).

**Status: **win**, certified to a proved bound (239× the tolerance).**

| Seed | KDSL | Eager | `torch.compile` | KDSL / faster (device) | (CUDA graph) | allclose vs eager | Proved bound / tolerance | Measured error / tolerance |
|---|---:|---:|---:|---:|---:|---|---:|---:|
| 20261026 | 8.365 | 8.521 | 8.565 | 1.019 | 1.008 | 0 violations (max diff 6e-08) | 238 | 0.0076 |
| 20261154 | 8.378 | 8.534 | 8.630 | 1.019 | 1.007 | 0 violations (max diff 6e-08) | 239 | 0.0056 |

Device-event medians in ms, 2 rounds × 20 interleaved repetitions in one fresh process per seed (`kernelbench_l2_gemm/run.py`).

## Pipeline

One exact `SourcePipeline` of the kernelbench_l2_gemm stage kinds (#480): the exact GEMM; a fold per row and pooled position over its 16 biased GEMM words from +0, `/ 16`, GELU (the L1 #26 form with the declared `fp32-erf-approx/v1`), `· 2`; the row max fold (from −inf, `v <= acc ? acc : v`). The GEMM is `contraction.ordered_fp32_tiles` with tile `[128,128,16,32,64,4,2]`. The sigmoid is the stable form of `stages.emit_sigmoid`: `e = exp(-|v|)` with the declared `fp32-exp-approx/v1`, then `e/(1+e)` or `1/(1+e)`.

## Numerical policy

[kernelbench_l2_gelu_gemm/ChainPolicy.v](../../../../src/policies/kernelbench_l2_gelu_gemm/ChainPolicy.v), `l2_gemm98_error`, composes the biased GEMM envelope, `l2_window_mean`, the GELU transport (`l2_gelu_word_error`, `policy_gelu_erf_lipschitz`), `policy_transport_scale` and `policy_transport_max_fold` against the exact real chain. The problem's `certificate` callback (certificate.py) evaluates the bound in FP64 at every output, using the traced (device-bitwise) words and the FP64 product of the caller words. Every output lies inside the bound. The bound is dominated by `γ_K Σ|x||w|` of the ordered dot product.

## Checks

- **Original shape** (`run.py`):
  - intake, registered schedules and fresh replay of every stage and of the pipeline, then receipt-bound cubins;
  - every workspace and output word bitwise against the independent trace (`oracle.py`, with the C traces of the declared exp and erf), from poisoned workspaces;
  - inputs, parameters and guards unchanged;
  - `allclose` against eager, and margins against a float64 Model;
  - a post-timing recheck.
- **Small checks** (`small.py`): five value families at complete, zero and partial activity, modeled (the candidate equals the ordered original sources, which equal the trace) and natively at residues 0 and 4 with 4096-byte guards; compute-sanitizer memcheck on the native small callers reports 0 errors (evidence/memcheck.txt).

Evidence: `evidence/` (construction, validation and result records of both seeds, small checks).

## Checked pooled maximum packets

The ordinary sequence is strict FP32 GEMM followed by biased AvgPool of
16 contiguous words, GELU, scale by two and ordered row maximum. The
packet sequence keeps the same GEMM and the same FP32 order inside every
pool. Each packet evaluates eight consecutive pooled words and writes a
maximum word and an unordered flag. A second kernel traverses packets in
the original order. The two intermediate arrays contain 131,072 words in
total on the original 1024×8192×8192 workload. The materialized pooled
array contains 524,288 words.

The source maximum uses `value <= accumulator` to retain the accumulator.
A NaN resets the accumulator to that NaN, and the following value then
resets it again. The packet flag makes the packet's suffix after its last
NaN replace the previous accumulator. A packet with no NaNs checks the
previous accumulator first, preserving the sign of the first zero in a
tie. `PooledOrderedMax.v` proves this identity for raw binary32 words,
including infinities and NaN payloads. Binding checks the original source, that row maximum is the only
reader of the pooled intermediate, and the shared active-row constraints. The ordinary route remains the benchmark control.

The comparison runner validates complete, partial and inactive calls,
unchanged inputs, exact staged output words and both allocation guards.
It uses the same original model and inputs for eager precision references
and records the independent 1e-4, 1e-2 and literal Torch TF32 tiers. Then it
times direct resident CUDA calls and CUDA graphs for the complete model and
the materialized tail. All precision and caller checks are outside timing.

```sh
python3 -B -m bench.problems.kernelbench_l2_98.compare_packets \
  --output "$OUT" --upstream "$UPSTREAM"
```

`--build-only` emits and replays the physical schedules without loading
the resulting binaries on a GPU.

Add `--direct-rne` for the materialized TF32 comparison. It binds the same
checked GEMM to both arms and verifies that they load the same producer
cubin. The producer reads normal or zero FP32 operands with magnitude
below 2^54, rounds them to TF32 RNE and publishes a row-major FP32 product.
The runner checks the operand premises and the FP64 product of the rounded
operands before timing. The two tail schedules retain their exact source
operations and two launches. Both direct calls and graph replays contain
only the prepared kernels.

The archived Torch TF32 profile uses a cuBLAS ADDMM to publish biased
words, then one Triton CTA per row for AvgPool, GELU, scaling and maximum.
KCert's checked materialized GEMM publishes the raw product, which both
tail schedules bias before pooling. The archive's Kineto kernel duration
and new matched graph medians describe different timing scopes.

## One CTA per row on GH200

`compare_cta` binds the unchanged GEMM, biased AvgPool16 with the declared
`fp32-erf-approx/v1` GELU and scale, and ordered row-maximum sources. The
original four-chunk direct RNE producer still publishes raw product words.
The tail adds the one original bias before each ordered pool and emits one
output word per active row.

A 128-thread CTA produces the 512 pooled values in private shared memory.
After the first barrier it summarizes contiguous eight-value packets. A
second barrier precedes the ordered merge. The 2,560 bytes of shared memory
hold the values and flags. The launch ABI omits the original global pooled
view, and the candidate makes no allocation for it. The source binding
requires the pooled intermediate to be private, checks original active
row equality and view separation, and keeps the original partial-row
multiple of 32. The [source binder and proofs](../../../../src/core/WgmmaPooledRowMax.v)
check packet coverage, distinct window owners, access bounds and the exact
raw-word maximum. The ordinary schedule remains available.

```sh
python3 -B -m bench.problems.kernelbench_l2_98.compare_cta \
  --upstream "$UPSTREAM" --output "$OUT/cta-pool"
```

`--build-only` replays and assembles the two schedules without a GPU.

The Vista ARM preflight reproduced the common GEMM and both ordered-tail
cubins byte for byte. The fused cubin uses 29 registers, 2,560 bytes of
dynamic shared memory, two CTA barriers and one global output store. It
has scalar global loads for raw GEMM and bias, 128-bit shared loads, and
no local-memory instructions. The archived Torch kernel uses the same
row-CTA geometry and receives already biased words from ADDMM. Its SASS
uses a shuffle reduction, 46 registers and 16 bytes of shared memory.
Compiler, cubin and Torch archive identities

Both original seeds ran on Vista job `1173768` with the same loaded
producer cubin in each arm. The fused tail removed one launch and
524,288 FP32 workspace words. Its output matched the staged output
bitwise for 1024, 64 and zero active rows. The raw-word canary checked
NaN reset and first-tie signed zero. The RNE envelope, input premises
and output checks ran outside both timing scopes.

| Seed | Scope, µs | Ordered | One CTA | Faster matched Torch |
| --- | --- | ---: | ---: | ---: |
| 20261026 | Whole device events | 402.240 | 386.592 | 424.400 |
| 20261154 | Whole device events | 398.464 | 382.160 | 421.760 |
| 20261026 | Whole graph | 392.080 | 378.096 | 360.048 |
| 20261154 | Whole graph | 388.688 | 375.392 | 355.712 |
| 20261026 | Resident tail graph | 56.832 | 42.736 | |
| 20261154 | Resident tail graph | 57.360 | 42.320 | |

The fused tail improves each whole-call median against the matched
ordered route. Its weakest score against the faster Torch call is
`0.947575×`, outside the 5% band. Both seeds pass all three accuracy tiers
and have the same maximum absolute deviation from eager FP32 as the
matched Torch TF32 reference.
Original native checks, medians and loaded identities

`compare_cta --raster column-first` compares the row-first and
column-first K4 materialized RNE producers with the same one-CTA tail in
each arm. It pins both producer cubins and the shared tail cubin, then
requires bitwise agreement of the complete materialized product and
the final outputs at full, 64-row and zero activity. The original
ordered tail is used for the raw NaN and signed-zero canary before
the pair is timed. Both graph and event scopes time only the two
bound resident launches for either arm.

Add `--build-only --raster column-first` to replay and assemble the pair
without a GPU. The sealed materialized placement changes the traversal
order of paired tiles with the same output publication and K order.

## Matched TF32 packet measurements

Both original seeds used the exact same direct TF32 RNE GEMM cubin in
both arms on Vista job `1173564`. The packet route reduced the tail
intermediate from 524,288 to 131,072 words. Both arms retained two tail
launches. They matched every active producer and result word at
full, 64-row and zero-row activity, as well as the independent
signed-zero and NaN-reset canary. Guards, inactive workspaces and
graphs passed. Both seeds met all three accuracy tiers. The input and
weight checks and FP64 RNE envelope ran outside timing.

| Seed | Scope, µs | Ordered | Packets | Fastest matched Torch |
| --- | --- | ---: | ---: | ---: |
| 20261026 | Whole device events | 387.088 | 411.472 | 411.120 |
| 20261154 | Whole device events | 395.872 | 420.688 | 418.944 |
| 20261026 | Whole graph | 379.712 | 406.064 | 349.600 |
| 20261154 | Whole graph | 388.288 | 412.112 | 355.712 |
| 20261026 | Native tail graph | 55.456 | 79.760 | |
| 20261154 | Native tail graph | 56.576 | 79.744 | |

The ordered tail remains selected. Its worst matched ratio against Torch
is 0.916103×. The packet ratio is 0.860948×. There is no mutable model
state. The packet option remains useful for studying the reduced
workspace and its raw-word preservation.
Original native checks and receipt hashes
