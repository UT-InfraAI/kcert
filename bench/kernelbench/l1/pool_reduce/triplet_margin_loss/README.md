# KernelBench FP32 triplet-margin loss

This study tracks [issue #307](https://github.com/ut-infraai/kcert/issues/307), part of [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `torch.nn.TripletMarginLoss(margin=1.0)` to three FP32 `[32768, 8192]` inputs (1 GiB each).
`anchor` is `rand * scale` with one scalar `scale = rand(())`; `positive` and `negative` are `rand`. The output is one FP32 scalar.
[problem.json](problem.json) records the source, evaluator and MIT-license identities.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

PyTorch defines `d(x, y) = vector_norm(x - y + eps, 2, dim=-1)` with `eps = float32(1e-6)` = `0x358637BD`, and returns
`mean(clamp_min(margin + d(a, p) - d(a, n), 0))`. Both eager (`at::pairwise_distance`) and the decomposition used by
`torch.compile` (`torch._refs.nn.functional.pairwise_distance`) add `eps` after the subtraction.

## Status

**The target is met with registered passes.** The warp chain (tree `warp-w1024x32`, plan `u64-x1`) beats warmed
`torch.compile` on both seeds in the conservative queued device-event scope: **1.0197×** and **1.0208×**.
Its first stage uses [`loop.warp_fold_tree`](../../../../../docs/WARP_FOLD_TREE.md) (#324), which replaces the stage-1
partial stores with an exact XOR-shuffle tree. See [warp chain](#warp-chain-accepted-result).

The earlier five-stage chain below ties `torch.compile` in the queued scope (0.993×). It is kept as a reference.

## Warp chain (accepted result)

[workload.py](workload.py) `warp_fixture` is one admitted source per row: 64 independent FP32 carries (32 owners ×
positive/negative) over the stage-1 steps and lane order, the fixed tree `s[j] = s[j] + s[j + h]`
(`h = 16, ..., 1`), two `sqrt.rn`, the loss, and one store. Its chain is `losses → sum1 [32, 1024] → sum2 [32, 32] → mean`.
The tree label `warp[-k<lanes>]-w<widths>` sets `row_lanes = 0`, and the plan `u<unroll>-x<warps per block>` applies
`loop.unroll_hint` to the fold and then `loop.warp_fold_tree [32, warps]`. The sums and mean keep their registered schedules.
With contract-facts metadata, the losses stage emits one warp per row: 10 `nvvm.shfl.sync bfly`, a lane-0 loss and store,
65 registers and no local memory. The selected emission, replay, construction and source are retained.
The losses tree differs from the old chain's increasing fold of 16 partials, so both are exact against their own sources.

Original shape, 80 interleaved samples per operation (2 rounds of 40). Values are medians, with the standard deviation after ±:

| Seed | Scope | KDSL `u64-x1` (ms) | KDSL `u16-x1` (ms) | Eager (ms) | `torch.compile` (ms) | KDSL vs compile |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **1.76947** ± 0.0019 | 1.77459 | 7.62214 | 1.80429 ± 0.0045 | **1.0197×** |
| 20261024 | device events | 1.78483 | 1.79200 | 7.68614 | 2.11200 | 1.183× |
| 20261025 | queued device events | **1.76947** ± 0.0023 | 1.77562 | 7.62163 | 1.80634 ± 0.0044 | **1.0208×** |
| 20261025 | device events | 1.78125 | 1.78790 | 7.66208 | 2.04083 | 1.146× |

Gates (seed 20261024, seed 20261025):

- every stage output (32,768 losses, 1024 and 32 sums, the scalar) is bitwise equal to the strict chain oracle;
- the scalar is bitwise equal to eager PyTorch on seed 20261024, and within 1.2e-7 of it on seed 20261025;
- all 3 GiB of inputs and every guard are unchanged;
- the losses stage at 12,345 and 0 active rows leaves every inactive output and guard byte poisoned;
- zero-activity later stages write nothing;
- each stage history replays byte-identically in a fresh process.

Small trees `warp` (one warp per block) and `warp_blocks` (four warps per block, two inactive) pass the complete model
checks for every family and activity (`run.py --trees warp,warp_blocks`), and the native checks on GPU 1 (native record).
The registered fused stage alone takes 1.760 ms, against 1.763 ms for the earlier hand-written prototype.

## Source chain

[workload.py](workload.py) generates every stage at any static capacity; [stages/](stages) holds the small fixture.
Each source is admitted unchanged and receives its own registered schedule, fresh replay and build receipt.
Each stage reads the previous stage's complete, initialized output buffer as a readonly input.

| Stage | Source | Original capacity | Computation |
| --- | --- | --- | --- |
| `distances` | [distances](stages/distances/source.mlir) | 16384 row groups × 32 owners | Per row and owner `j < 16`: one zero-initialized two-carry fold over 128 steps of the 4 adjacent columns `4(16k + j) + l`. The positive and negative terms share the anchor loads. Both partials are stored as `[2, 2 rows, 16]` per two-row group. |
| `losses` | [losses](stages/losses/source.mlir) | 256 groups × 128 rows | Per row: two-carry increasing fold of the 16 positive and 16 negative partials, two `sqrt.rn`, `(1 + d_p) + d_n·(-1)`, `select(0 > g, 0, g)` |
| `sum1` | #237 [sum source](../sum_reduction/workload.py) | `[32, 1024]` | Increasing-row fold of 32 losses per column |
| `sum2` | #237 sum source | `[32, 32]` | Increasing-row fold of 32 sums per column |
| `mean` | the hinge-loss [mean stage](stages/mean/source.mlir) | 32 | Increasing fold of 32 sums, then one FP32 division by 32768 |

Each term is `t = (a + y·(-1)) + eps`, squared.
Public intake refuses `arith.subf` (#293), and multiplication by -1 is an exact negation, so `a + y·(-1)` is bitwise the rounded `a - y` for every non-NaN result.
LLVM folds the negation into the addition (`FADD R, R, -R`).
`select(0 > g, 0, g)` is `clamp_min(g, 0)` = `g < 0 ? 0 : g`, including `-0` (kept) and NaN (propagated).
The comparison uses `ogt` with the constant first; public intake admits only `ogt`, `ole` and `uno`.
Every operation is one nearest-even FP32 operation; no fast-math flag is used and no pass changes any order.

## Numerical boundary

The upstream operator does not specify a reduction tree.
KDSL proves each stage exact against its own source; agreement with PyTorch is a finite measurement ([#243](https://github.com/ut-infraai/kcert/issues/243)).

- Each row sum has 526 rounded additions on its path (511 within an owner, 15 across owners), so it is within γ₅₂₆ ≈ 3.1e-5 relative of the exact sum of the same rounded terms. Each distance is within γ₅₂₆/2 + u after `sqrt.rn`.
- The loss subtracts two distances near 37. Its worst-case absolute error is therefore about 1.2e-3, which is above the evaluator tolerance. The same holds for any FP32 order, including PyTorch's.
- Losses are nonnegative, and the mean path adds 93 rounded additions (γ₉₃). Division by 2^15 is exact unless the result is subnormal.

Measured: the KDSL scalar is **bitwise equal** to eager PyTorch on both original-shape seeds, and within 4.7e-8 / 8.5e-8 of an FP64 evaluation.

## Selected registered schedule

Tree `o16-k4-q2-r128-w1024x32`, plan `u64-l64`. Each stage applies `index.narrow_readonly [32]` at its fold, `loop.unroll_hint`, and `loop.map_output_folds_tiled` with `static_launch`.
Stage 1 uses the strided two-slot stores of the tiled mapping. A fresh process reconstructs each history from the original source and replays the exact emission.

| Stage | Unroll | Tiled mapping `[groups, block, tiles]` | Launch | Registers | Loads |
| --- | ---: | --- | --- | ---: | --- |
| `distances` | 64 | `[16384, 32, 1]` | 16384 × 32 | 64 | 192 `LDG.E.128` |
| `losses` | 8 | `[256, 64, 2]` | 512 × 64 | 29 | scalar |
| `sum1` | 16 | `[1, 256, 4]` | 4 × 256 | 32 | scalar |
| `sum2` | 16 | `[1, 32, 1]` | 1 × 32 | 42 | scalar |
| `mean` | 16 | `[1, 32, 1]` | 1 × 32 | 36 | scalar |

No stage uses spills, local memory or shared memory.
The selected emissions, replay records, build receipts, constructions and SASS keep the artifact identities.

- KDV starting revision `f39ecd2c` (`origin/main`). KernelBench `423217d9`, level 1 problem 99.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`. No other compute process used GPU 1 during the confirmations.
- Strict backend: CUDA 12.3, `--fmad=false`, no flush-to-zero or fast math.
- Build identity `038cc4f4acd2026dbd05e9453975fd9cd62d917a81ccf3c40bca6a8cb91e4af3`; native compiler executable SHA-256 `edb9af201effc881962cafeee8a14c17c5fdd9010b36543ceaeb9016f89210f4`.

## Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).
Each sample brackets one complete operator: all five KDSL launches, or the complete PyTorch forward, including its returned-output allocation.
Values are medians, with the standard deviation after ±.

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | KDSL vs faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | 1.80736 ± 0.0030 | 7.62163 | **1.79507** ± 0.0036 | **0.9932×** |
| 20261024 | device events | 1.82067 ± 0.0052 | 7.64723 | 1.92973 ± 0.0984 | 1.0599× |
| 20261024 | synchronized host | 1.82914 | 7.65371 | 1.92658 | 1.0533× |
| 20261025 | queued device events | 1.80634 ± 0.0026 | 7.62061 | **1.79302** ± 0.0037 | **0.9926×** |
| 20261025 | device events | 1.82067 ± 0.0052 | 7.64621 | 1.92512 ± 0.0524 | 1.0574× |
| 20261025 | synchronized host | 1.83079 | 7.65456 | 1.95723 | 1.0691× |

The queued scope records the events after a device busy-wait, so host dispatch is excluded from every operation. It is the conservative scope, and in it the registered chain loses by 0.7%.
`torch.compile` generates one fused two-norm reduction kernel (one 16-warp program per row) followed by two small mean kernels.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

## Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | On both seeds every stage output equals the strict chain oracle bitwise: 1,048,576 partials, 32,768 losses, 1024 and 32 sums, and the scalar. The scalar meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch, and is bitwise equal to it. |
| Oracle cross-check | The device stage-1 oracle (torch FP32 operations in source order) matches CPU NumPy bitwise on rows 0, 1, 16384 and 32767. The device and host stage-1 layouts agree. Later stages are evaluated by NumPy with correctly rounded `sqrt`. |
| Inputs, guards and inactive bytes | All 3,221,225,472 input bytes are regenerated and compared after every validated launch, and every allocation guard is unchanged. Stage 1 at 6172 and 0 active row groups, and stage 2 at 85 and 0 active groups, leave every inactive output and guard byte poisoned. Zero-activity `sum1`, `sum2` and `mean` write nothing. |
| Small complete callers | Modeled: 630 complete stage observations and 54 chained scalars over three trees and 18 families. The trees are two-row groups; one-row groups with inactive threads and multi-group blocks; and three-row groups over two column tiles, with loss groups crossing them. Each stage runs at every activity count, and the chained scalar is compared bitwise with the NumPy oracle. Native: the same 630 stage callers on GPU 1. The 420 exact-family callers use the shared wrapper with exact bytes. The 210 NaN-family callers use the package launcher with 64-byte external guards and NaN-class comparison on active output words only. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 70 instrumented native stage callers (record). |
| Replay | Every stage history replays byte-identically in a fresh process, for small and original-shape sources. |

The families cover:

- the upstream distribution, mixed signs and equal inputs;
- clamped and unclamped losses;
- zeros and signed zeros, eps-dominated distances, and subnormal and underflowing terms;
- rounded differences and varying magnitudes;
- infinities and infinity differences;
- NaNs in each input, and overflow.

## Schedule search

The stage screens time each stage alone and the full chain, with 20 queued samples each.
Validated screens retain complete original-shape runs.

- **Stage-1 geometry:**
  - One-row 32-thread blocks with 32 owners: 1.793–1.802 ms for unroll 2–64.
  - More owners per row are slower: 64 owners take 1.838 ms, 128 owners 1.892 ms.
  - Narrower row segments are slower: 16 owners in 16-thread blocks 1.869 ms; 8 owners and 4 rows per warp 1.846 ms.
  - Blocks with more than one warp are slower: 32 owners with 2 or 8 rows per block take 1.841 and 1.830 ms.
  - Wider packets are much slower: 8, 16 and 32 columns per owner take 1.816, 2.034 and 2.525 ms.
  - Per-lane accumulators do not help: 1.791 ms.
  - Best: 16 owners with two rows per one-warp block, unroll 64, **1.789 ms** (1.80 TB/s).
- **Tail:** the loss stage takes 23.6 µs with 32 owners and 10.2 µs with 16. The (1024, 32) sum tree costs about the same as (128,).
- **Why the gap remains:** Triton kernels on the same buffers isolate the cost of the partial stores. With one warp per row, a kernel takes 1.765 ms with one store per row and 1.792 ms with 32 per distance, and 1.759 ms when the 32 stores go to an L2-resident region. The interleaved partial writes cost more than their 4–8 MiB. Removing them needs a cross-lane join, which no registered pass provides for this source.

## Capability request and prototype

[#324](https://github.com/ut-infraai/kcert/issues/324) asks for the warp-cooperative exact tree.
Its request contains the admitted single-kernel source (`fused_fixture`) with 64 independent carries per row and the explicit tree. `loop.distribute_carries` refuses that source.
The request also contains the hand-edited `ManualExperiment` prototype: an XOR-shuffle tree over the 32 owners and the loss at lane 0.

On both seeds, the prototype's 32,768 losses are bitwise equal to the source-tree oracle, the inputs and guards are unchanged, and the scalar meets the criterion.
In the queued scope it takes 1.7756 / 1.7746 ms, against 1.7930 / 1.7925 ms for `torch.compile`: **1.010×**.
It is experimental-unverified and is not claimed as a result.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 bench/problems/kernelbench_triplet_margin_loss/run.py --output outputs/triplet-307/model
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. python3 bench/problems/kernelbench_triplet_margin_loss/run.py --native \
  --output outputs/triplet-307/native
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_triplet_margin_loss/run.py --native --smoke \
  --output outputs/triplet-307/sanitized
CUDA_VISIBLE_DEVICES=1 PYTHONPATH=. <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_triplet_margin_loss/experiment.py --output outputs/triplet-307/full \
  --plans u64-l64 --label confirmed --seed 20261024 --repetitions 40 --rounds 2
```

The original-shape runner generates every input on the device from per-chunk seeds and writes no tensor to disk.
Every native phase holds `/tmp/kcert-gpu.lock`.
A plan is `u<stage-1 unroll>[-b<block>][-g<groups>][-l<loss block>][-m<loss unroll>]`.
`--tree o<owners>[-k<lanes>]-q<row lanes>-r<loss group rows>-w<w1>x<w2>` selects another tree.
`compact.py` replaces encoded candidate bytes in run records with their digests before retention.

## Boundaries

- The operator chains five independently admitted sources through caller buffers, and the host enqueues the launches in order on one stream. The chained small callers and the bitwise original-shape stage checks test this composition. There is no single admitted source theorem for it.
- The PyTorch correspondence rests on finite evidence and the bounds above. No equivalence to PyTorch's reduction order is claimed.
- The pinned LLVM backend performs the 16-byte load combination and the negation fold inside the existing external backend boundary. The stage-1 caller contract requires 16-byte alignment.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 3 GiB original-shape run.
