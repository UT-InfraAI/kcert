# KernelBench FP32 hinge loss

This study tracks [issue #268](https://github.com/ut-infraai/kcert/issues/268), part of wave 3 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.mean(torch.clamp(1 - predictions * targets, min=0))`.
`predictions` is FP32 `[32768,32768]` (4 GiB), `targets` is FP32 `[32768]` with values ±1 broadcast along the last dimension, and the output is one FP32 scalar.
[problem.json](problem.json) records the source, evaluator and MIT-license identities.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

## A full reduction as a fixed tree of sources

Public KDSL intake accepts one kernel function and one launch per source.
A grid-wide reduction to one value therefore needs several launches.
This package writes the operator as an explicit FP32 tree of four ordinary sources.
Each source is admitted unchanged and receives its own registered schedule and receipt.
Each stage reads the previous stage's complete, initialized output buffer as a readonly input.

| Stage | Source | Original capacity | Computation |
| --- | --- | --- | --- |
| `partials` | [hinge partials](stages/partials/source.mlir) | 128 row groups × 8192 packets | Zero-initialized fold of 1024 hinge terms: 256 rows, and four adjacent columns in each row |
| `sum1` | #237 [sum source](../sum_reduction/workload.py), one batch | `[128, 8192]` | Increasing-row fold of 128 partials per column |
| `sum2` | #237 sum source, one batch | `[64, 128]` | Increasing-row fold of 64 sums per column |
| `mean` | [mean stage](stages/mean/source.mlir) | 128 | Increasing fold of 128 sums, then one FP32 division by 2^30 |

The [workload generator](workload.py) produces every stage at any tree shape, including the small checked trees.
The stage-1 term is `select(1 + p*(-t) <= 0, +0, 1 + p*(-t))`.
This term is bitwise equal to `clamp(1 - p*t, min=0)` for every non-NaN result, and a NaN propagates.
Every addition, multiplication, comparison and the division is one nearest-even FP32 operation fixed by the source.
No pass changes any addition order, and no fast-math flag is used.

Within a row, a packet reads four adjacent columns.
The stage-1 contract requires 16-byte aligned `predictions` and `targets` views.
With the `contract-facts` emission recipe, LLVM combines each packet's four scalar loads into one 16-byte load (`LDG.E.128`).
The emitted MLIR still contains the four scalar loads checked by the compiler.
The combination is inside the existing external backend boundary.

## Numerical boundary

The upstream operator does not specify a reduction tree.
KDSL proves each stage exact against its own source.
The accepted tree must have a source-bound worst-case relative error below the evaluator's `rtol`.
Timing chose among trees that meet this bound; timing is not evidence of correspondence.
Every hinge term is nonnegative.
Each leaf-to-root path has at most 1023 + 127 + 63 + 127 = 1340 rounded additions, and division by 2^30 is exact.
In the absence of overflow, the tree sum is within γ₁₃₄₀ = 1340u/(1−1340u) < 7.99e-5 relative of the exact sum of the same rounded terms (u = 2^-24).
Agreement with PyTorch's own, unspecified reduction remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
Measured differences from actual eager PyTorch are 1.2e-7 and 6.0e-8 on the two original-shape seeds.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover two trees and 15 data families.
The families include the upstream distribution, general targets, zero and negative margins, signed zeros, subnormal products, varying magnitudes, infinities, NaNs and overflow.
They also cover every stage-1 active row-group count, zero-activity later stages, inactive threads and threads that own several packets.
Each stage is replayed in a fresh session.
The chained check feeds each stage's observed output bytes into the next stage and compares the final scalar bitwise with the NumPy tree oracle.

```sh
python3 bench/problems/kernelbench_hinge_loss/run.py --output outputs/hinge-268/model
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_hinge_loss/run.py --native \
  --output outputs/hinge-268/native
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_hinge_loss/run.py --native --smoke \
  --output outputs/hinge-268/sanitized
```

The original-shape runner generates every input on the device from per-row-group seeds and writes no tensor to disk.
After each validated launch it checks the following:

- every stage output matches the strict device tree oracle bitwise;
- the device oracle matches CPU NumPy bitwise on sampled complete row groups and at every later stage;
- the final scalar meets the pinned criterion against the actual eager Model;
- every input byte is regenerated and compared;
- every allocation guard is unchanged;
- inactive stage-1 outputs at 77 and 0 active row groups are unchanged;
- zero-activity later stages write no output byte.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_hinge_loss/experiment.py --output outputs/hinge-268/full \
  --plans u8 --label confirmed --seed 20261024 --repetitions 40 --rounds 2
```

Every native phase holds `/tmp/kcert-gpu.lock` and uses physical GPU 1.
The runner measures every candidate alongside the actual eager Model and warmed `torch.compile`, interleaved in matched resident device-event scopes.
The queued scope records the same events after a device busy-wait, which excludes host dispatch gaps from every operation.
Synchronized host latency is reported separately.
`compact.py` replaces encoded candidate bytes in run records with their digests before retention.

## Result

Status: the optimization target is met.
The registered schedule wins repeatably on GPU 1 over the faster PyTorch baseline, warmed `torch.compile`, at the original shape.
No compiler, proof or shared-layer file changed.

- KDV starting revision: `33cab978` (`origin/main`). KernelBench revision `423217d9`, level 1 problem 100.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`.
- Strict backend: CUDA 12.3, `--fmad=false`, no flush-to-zero or fast math.
- Build identity `c7864214498d5bff40fb3758bf2fa18d7c562bdc85df219b91e0945d7ca55b05`; native compiler executable SHA-256 `e00e0706e6a45a923ccc4e0b89affc5792115bdfee7fe04320a743cfe81bef45`.

### Selected registered schedule

Each stage's history applies three existing registered passes: `index.narrow_readonly [32]` at the row fold, `loop.unroll_hint`, and `loop.map_output_folds_tiled` with `static_launch`.
A fresh process reconstructs each history from the original source and replays the exact emission.

| Stage | Unroll | Tiled mapping `[groups, block, tiles]` | Launch | Registers |
| --- | ---: | --- | --- | ---: |
| `partials` | 8 | `[128, 256, 32]` | 4096 × 256 | 32 |
| `sum1` | 16 | `[1, 256, 32]` | 32 × 256 | 32 |
| `sum2` | 16 | `[1, 128, 1]` | 1 × 128 | 32 |
| `mean` | 16 | `[1, 32, 1]` | 1 × 32 | 36 |

No stage uses spills, local memory or shared memory.
The selected emissions, replay records, build receipts, constructions and SASS are in evidence/selected.
Stage 1 has eight `LDG.E.128` loads in its unrolled row loop.
The stage takes 2.371 ms alone, about 1.81 TB/s.
The three later stages add about 16 µs.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).
Each sample brackets one complete operator: all four KDSL launches, or the complete PyTorch forward, including its returned-output allocation.

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **2.387456** ± 0.0075 | 18.388992 | 2.438144 ± 0.0051 | **1.0212×** |
| 20261024 | device events | 2.400768 ± 0.0100 | 18.465792 | 2.676736 ± 0.1159 | 1.1149× |
| 20261024 | synchronized host | 2.413449 | 18.476585 | 2.679241 | 1.1101× |
| 20261025 | queued device events | **2.385920** ± 0.0081 | 18.390017 | 2.438656 ± 0.0048 | **1.0221×** |
| 20261025 | device events | 2.402304 ± 0.0117 | 18.475520 | 2.632704 ± 0.0622 | 1.0959× |
| 20261025 | synchronized host | 2.413054 | 18.485776 | 2.644388 | 1.0959× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 2.1% over warmed `torch.compile`.
In the ordinary device-event scope, `torch.compile` also includes its host dispatch, so the margin is larger and more variable.
Eager PyTorch materializes three full-size intermediates and is 7.7× slower.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, every stage output matches the strict device tree oracle bitwise: 1,048,576 partials, 8192 and 128 sums, and the scalar. The final scalar meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch, with differences of 1.19e-7 and 5.96e-8. |
| Oracle cross-check | The device oracle matches CPU NumPy bitwise on complete row groups 0, 64 and 127, and at every later stage. |
| Inputs, guards and inactive bytes | All 4,295,098,368 input bytes are regenerated and compared after every validated launch. Every allocation guard is unchanged. Stage-1 outputs beyond 77 and 0 active row groups, and zero-activity later stages, leave every poison byte unchanged. |
| Small complete callers | Modeled: 210 complete stage observations and 30 chained scalars over 2 trees and 15 families. Native: the same 210 stage callers on GPU 1. Initialized inputs, inactive outputs and guards are exact. NaN outputs are compared by class only in source-derived active arithmetic slots. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 28 instrumented native stage callers (record). |
| Replay | Every stage history replays byte-identically in a fresh process, for small and original-shape sources. |

### Schedule search and losing trials

Screen 1 compared stage-1 unroll 2, 4, 8 and 16, block widths 128 and 512, and 64 batch groups, all with complete validation.
Unroll 4–16 and block widths 128–512 are within 0.2% of each other, at 2.395–2.399 ms.
Unroll 2 takes 2.474 ms.
Assigning two row groups to each block (64 batch groups) takes 2.520 ms.
Screen 2 adds the queued scope: unroll 8 and 16 both take 2.3859 ms.
The selected plan uses unroll 8.

The exploration summaries record the steps that led to the lane packet.
These records predate the queued scope and use one seed and 24 samples:

- A one-column stage-1 source (32 row groups of 1024 rows) uses scalar 4-byte loads. With registered passes it takes 2.676 ms, against 2.562 ms for `torch.compile`: 4.4% slower.
- Its stage 1 alone takes 2.65–2.84 ms over every row-group count, unroll and block width tried (a stage-only screen, not retained).
- An explicitly unverified hand-edited MLIR prototype with 16-byte vector loads takes 2.511 ms, which identified load width as the bottleneck.
- Four-column packets with 32 row groups give only 1024 blocks and take 2.528 ms. Packets with 64, 128 or 256 row groups take 2.402, 2.396 and 2.411 ms. Eight-column packets take 2.511 ms.
- With later-stage widths `(8192,64)`, `(16384,128)`, `(16384,256)` or `(32768,256,16)`, the complete operator is within 6 µs of the selected `(8192,128)` in the queued scope (not retained).

The selected lane-packet source needs no new pass.
The existing tiled output-fold mapping accepts the packet's single carry and row-major store.
LLVM vectorizes the loads.
No capability issue was required.

### Boundaries

- Each stage is an exact registered refinement of its own source. The complete operator chains four independently admitted sources through caller buffers, and the host enqueues the launches in order on one stream. The chained small callers and the bitwise original-shape stage checks test this composition. It is not a single admitted source theorem.
- The tree's PyTorch correspondence is finite evidence plus the source-bound γ₁₃₄₀ bound above. No universal equivalence to PyTorch's reduction order is claimed.
- The pinned LLVM backend performs the 16-byte load combination, inside the existing external printer, compiler and device boundary. The stage-1 caller contract requires 16-byte alignment.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 4 GiB original-shape run.
