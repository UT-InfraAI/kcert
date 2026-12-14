# Source-checked paired INT4 decode

`integer.pack_int4_decode/v1` is a shared registered compiler pass.
It checks source load addresses and bit positions before it emits packed FP16
arithmetic. The pass adds no target or numerical premise. The AWQ GEMV pipeline
keeps the `fp16-rounded-dot/v1` policy and its existing caller contract.

The implementation is committed as `7d24dca7`. The
[pass guide](../src/forms/integer_int4_pair/README.md) gives the API and file map.
The [evidence index](validation/packed_output_tiles/paired-decode/evidence.json)
records the validation and benchmark artifacts.

## Matched latency result

The fastest new recipe combines paired decode, packed multiplication, and
tiling. It takes 18.464 us on the random fixture and 18.440 us on the dyadic fixture. The prior selected kernel takes
23.096 us on random inputs. The speedup over the prior recipe is 1.25 times, with 20.1 percent lower latency.
Marlin's FP32-reduction wrapper takes 12.240 us in this run.
The new recipe takes 1.51 times Marlin's latency.

![Paired INT4 decode latency](validation/packed_output_tiles/paired-decode/latency.svg)

| Pipeline | Random (us) | Dyadic (us) |
| --- | ---: | ---: |
| Earlier parallel control | 24.428 | 24.404 |
| Prior selected tiling | 23.096 | 23.080 |
| Paired decode and packed multiplication | 51.304 | 51.220 |
| Paired decode, packed multiplication, and tiling | 18.464 | 18.440 |
| Paired decode, scalar multiplication, and tiling | 18.464 | 18.440 |
| vLLM native AWQ, split 8 | 19.448 | 19.332 |
| vLLM Marlin, FP32 reduction | 12.240 | 12.256 |

All four compared compiler variants pass every output and guard check on both
fixtures. Each fixture has 4096 checked output values. Their output-bit hashes
match the earlier parallel control. The untiled paired-and-packed candidate
also passes all 11 extended native caller cases. The two tiled paired variants
have the timing-fixture checks and shared correctness proofs. The selected
packed tiled recipe also passes a 129-row case with uninitialized output.
This exercises its copied cleanup body and checks all 4096 outputs and guards.

This is one matched study for M=1, K=N=4096, group size 128, on A100 80 GB PCIe
GPU1. vLLM is pinned to 0.30.0 and Torch to 2.13.0+cu130.
Each median uses 30 samples of 128 resident CUDA graph calls.
The first timing event was held until extended validation finished.
The original CUDA-event method is restored before recording that event.
The saved barrier record includes the validation report hash and GPU conditions.

## What the pass changes

The source decodes two signed differences from packed 32-bit words.
Each lane shifts a weight word and a zero-point word, masks each value with 15,
subtracts the nibbles, and converts the result to FP16.

The pass needs two adjacent conversions. It checks that both lanes load their
weight from the same address. It checks the same property for the zero points.
Within each lane, the weight and zero-point shifts must agree. The first shift
must be in `[0,16)`. The second shift must be the first shift plus 16.

The native sequence extracts both lanes with a packed mask of `0x000f000f`.
It inserts the FP16 encodings of positive and negative 1024. In each lane,
the encoded values represent `1024 + weight` and `-1024 - zero`.
One `add.rn.f16x2` gives both integer differences exactly. Each result lies
between negative 15 and positive 15 and has an exact FP16 representation.
The existing `floating.pack_half2` pass can then pack the two scale multiplies.
In this matched study, packed and scalar multiplication have equal measured
latency after pairing and tiling.

These layout checks run on the host during compilation. The new decode adds
no GPU branch or runtime address test. The earlier numerical guards and exact
fallback path remain part of the selected reduction recipe.

## How the compiler proves the layout

The analyzer follows actual source definitions. Typed affine facts describe
constants, GPU coordinates, checked unsigned arithmetic, division, remainder,
and casts. Range checks rule out integer wraparound in these identities.
Scalar replay and capture aliases connect equal values with different SSA names.
Load facts connect an operand to a completed source load. A possible write
clears the memory-dependent facts.

For example, let two output columns be `8 * block + 2 * slot` and the next
column, with `slot` in `[0,4)`. Both columns select word `block` after division
by eight. Their AWQ bit positions are `4 * slot` and `4 * slot + 16`.
The checker derives these identities from the source operations.
It also connects the common row contribution through checked capture aliases.

The block coordinate stays symbolic. The checker handles each thread coordinate
for the current launch. The AWQ recipe has 128 such cases before final
coalescing and 1024 afterward. It checks both the main tiled body and cleanup
body when ordered tiling copies the decode.

The initial division rule needs coordinate coefficients divisible by the
constant divisor. This condition can reject a safe program that needs a
stronger arithmetic rule. The small two-way grouping test records this refusal.
The production recipe uses eight-way initial coalescing and passes the check.

The main source and arithmetic results are:

| Theorem | Result |
| --- | --- |
| `source_scalar_point_from_actual_prefix` | Checked facts hold at the selected source position |
| `checked_int4_pair_layout_inputs` | Checked load addresses and bit positions imply the actual lane operands |
| `native_int4_pair_matches_source` | The packed result equals both source conversion payloads |
| `checked_int4_site_native_matches_source` | The arithmetic law applies at a checked source site |
| `normalized_int4_function_actual_inputs` | Every checked macro site has valid operands in the current function |
| `context_sensitive_int4_emission_checked` | Native module emission requires the source-context check |

These proofs are shared. The AWQ package supplies source MLIR and finite pass
parameters. It supplies no kernel-specific Rocq theorem or proof callback.

## How the proof composes with later passes

The typed macro keeps both original scalar conversions as its reference.
The shared decoded-stage checker compares the complete decoded candidate with
the current stage. Equal scalar expansion lets it transfer modeled execution,
completion, caller conditions, and the numerical history. The decode adds zero
numerical error. FP32 carries and the output policy stay equal to the current
stage.

The native printer checks every paired macro against the current decoded
module. It repeats this check after later transformations. It also checks live
i32 native inputs, fresh result bindings, and unique helper names.
Copied macros get fresh helper names with the same scalar reference.

Coalescing exposed one missing analysis rule. Its rewritten capture branches
use different local GPU-query names. The new shared branch rule analyzes both
readonly branches. It carries their exported facts forward only when both
analyses agree. This rule has a proof for actual successful branch execution.
Tests also reject branches whose exported facts differ.

Native compiler and device conformance remain explicit premises. The packed
arithmetic uses the previously approved per-lane FP16 target contract.

## Validation status

The production proof build and both sealed compiler builds pass. All 21 new
model examples pass. All 389 component audit entries close with zero axioms.
The six paired-decode API tests, 22 existing tiling and fusion API tests, and
five packed FP16 API tests pass. Native and bytecode backends emit and replay
identical MLIR through pairing, packed multiplication, tiling, and coalescing.

The full strict audit closes all 11,729 entries with zero axioms. All 430
numerical constants have their exact reviewed dependency sets.

The untiled packed candidate passes all 11 extended native caller cases.
These cover empty domains, group boundaries, uninitialized output, exact and
exceptional-value fallback, random finite values, every FP16 scale encoding,
signed zeros, and subnormals. These finite native checks supplement the shared
proofs. All four compared compiler variants also pass the two timing-fixture checks.

## Benchmark recipe

The matched study uses A100 80 GB PCIe GPU1 on `h100-host`. The shape is M=1,
K=N=4096, with group size 128. It compares the prior selected tiled kernel,
paired decode with packed multiplication, and two tiled paired-decode variants.
The vLLM and Marlin baselines run in the same study.

```sh
python bench/problems/awq_gemv/optimizations/generated_fusion/build_verified.py \
  --output outputs/awq-paired --flat-scopes --pack-int4 --pack-half2
```

Add `--tile` for the tiled packed variant. Omit `--pack-half2` from that recipe
for the tiled scalar-multiply variant. The registered passes check every
proposed site and launch change. Receipts bind the source, target, numerical
policy, compiler, schedule, native binary, and loaded resource limits.

The untiled packed candidate uses 32 registers and 16 KiB shared memory.
The tiled packed candidate uses 44 registers and 16 KiB shared memory.
Both have zero local storage and stack bytes. Each has 64 blocks of 1024 threads.
The table and graph above show the matched latency results.

Each timing median uses 30 samples of 128 resident CUDA graph calls.
CUDA events include device execution and graph-internal launch cost.
Compilation, transfers, weight repacking, workspace setup, caller checks,
oracle work, and graph construction occur outside timing. Hardware counters
are unavailable. The untiled paired-and-packed candidate has all extended caller checks.
The two tiled paired candidates have the two timing-fixture checks.
The selected packed tiled recipe also has the cleanup-only native check.

## Observed host construction cost

| Recipe | Checked pass requests (s) | Native build, replay, and resource checks (s) |
| --- | ---: | ---: |
| Paired decode and packed multiplication | 100.3 | 227.3 |
| Paired decode, packed multiplication, and tiling | 186.4 | 513.5 |
| Paired decode, scalar multiplication, and tiling | 230.8 | 517.9 |

These are observed host costs for this checkpoint. They exclude some source
intake and search-emission calls. They include repeated checked-prefix replay
and static context validation. The logs do not measure proof-authoring time. The GPU timing interval excludes this work.

The current command-line interface rebuilds the checked prefix for fresh
caller and resource requests. Keeping one sealed session alive, or batching
fresh caller checks through it, is a useful next compiler engineering task.
Each caller must still get its own input-contract and initialization check.
