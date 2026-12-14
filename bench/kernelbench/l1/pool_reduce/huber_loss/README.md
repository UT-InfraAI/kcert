# KernelBench FP32 Huber (smooth L1) loss

This study tracks [issue #290](https://github.com/ut-infraai/kcert/issues/290), part of round 4 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.nn.functional.smooth_l1_loss(predictions, targets)`: `beta = 1.0` and mean reduction.
Both inputs are FP32 `[32768,32768]` (4 GiB each); `predictions` is `rand * scale` with one scalar `scale = rand(())`. The output is one FP32 scalar.
[problem.json](problem.json) records the source, evaluator and MIT-license identities.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

## The MSE tree with a smooth L1 leaf

The package reuses the fixed four-stage FP32 tree of the [MSE study](../mse_loss/README.md) (#289), which is the [hinge-loss](../hinge_loss/README.md) tree (#268) with two full-size inputs.
Only the stage-1 term changes.
Each source is admitted unchanged and receives its own registered schedule and receipt.
Each stage reads the previous stage's complete, initialized output buffer as a readonly input.

| Stage | Source | Original capacity | Computation |
| --- | --- | --- | --- |
| `partials` | [Huber partials](stages/partials/source.mlir) | 128 row groups × 8192 packets | Zero-initialized fold of 1024 Huber terms: 256 rows, and four adjacent columns in each row |
| `sum1` | #237 [sum source](../sum_reduction/workload.py), one batch | `[128, 8192]` | Increasing-row fold of 128 partials per column |
| `sum2` | #237 sum source, one batch | `[64, 128]` | Increasing-row fold of 64 sums per column |
| `mean` | the unchanged hinge-loss [mean stage](stages/mean/source.mlir) | 128 | Increasing fold of 128 sums, then one FP32 division by 2^30 |

The [workload generator](workload.py) produces every stage at any tree shape, including the small checked trees.

### The element term

PyTorch's CUDA kernel computes `z = abs(a - b); z < beta ? 0.5 * z * z / beta : z - 0.5 * beta`.
The stage-1 source spells the same operations in the same order:

```
d = p + t * (-1)                      the rounded p - t
z = d <= +0 ? d * (-1) : d            the L1Norm (#276) compare/select magnitude
term = beta > z ? ((0.5 * z) * z) / beta : z + (-0.5)
```

- Public intake refuses `arith.subf` (`source-admission-rejected`), so each subtraction is written as addition of an exact negation. IEEE 754 defines `x - y` as `x + (-y)`, so `d` and `z + (-0.5)` are bitwise the rounded `p - t` and `z - 0.5 * beta` for every non-NaN result (`0.5 * 1` is exact), and a NaN propagates.
- `math.absf` is not a source primitive. The compare/select magnitude yields `-0` for `d = +0`, which only enters the quadratic branch, where `(0.5 * -0) * -0 = +0`.
- The converter supports only the `ogt`, `ole` and `uno` predicates (`olt` raises `Only OGT, OLE and UNO floating predicates are supported`). `beta > z` is `z < beta` with swapped operands, the same ordered predicate including NaN.
- The source keeps the division by `beta = 1`. It is exact and LLVM removes it, so the emitted code has two multiplications and no division.

term-check.json compares the NumPy source-order term with PyTorch CUDA `smooth_l1_loss(reduction='none')` bit for bit: all 19 small-check families, 2^24 random FP32 bit-pattern pairs and 2^24 exponent-matched pairs near `beta` and in the subnormal range.
The original-shape runner repeats the comparison for all 2^30 terms of each seed, and every term is bitwise equal.

Within a row, a packet reads four adjacent columns of each input.
The stage-1 contract requires 16-byte aligned `predictions` and `targets` views.
With the `contract-facts` emission recipe, LLVM combines each packet's four scalar loads per input into one 16-byte load (`LDG.E.128`), inside the existing external backend boundary.
Every operation is one nearest-even FP32 operation fixed by the source.
No pass changes any addition order, and no fast-math flag is used.

## Numerical boundary

The upstream operator does not specify a reduction tree.
KDSL proves each stage exact against its own source.
Every term is nonnegative: the quadratic branch is a product of a magnitude with half of itself, and the linear branch is at least 0.5.
Each leaf-to-root path has at most 1023 + 127 + 63 + 127 = 1340 rounded additions, and division by 2^30 is exact unless the result is subnormal.
In the absence of overflow, the tree sum is within γ₁₃₄₀ = 1340u/(1−1340u) < 7.99e-5 relative of the exact sum of the same rounded terms (u = 2^-24), below the evaluator's `rtol`.
The terms themselves are bitwise PyTorch's.
Agreement with PyTorch's own, unspecified reduction remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
Measured differences from actual eager PyTorch are 2.2e-8 and 7.5e-9 on the two original-shape seeds.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover two trees and 19 data families.
The families include the upstream distribution, mixed signs, a linear-branch distribution, magnitudes at, just below and just above `beta`, equal inputs, signed zeros, subnormal differences, odd subnormal halving, subnormal products, rounded differences, varying magnitudes, infinities, infinity differences (`inf - inf`), NaNs in either input and overflow.
They also cover every stage-1 active row-group count, zero-activity later stages, inactive threads and threads that own several packets.
Each stage is replayed in a fresh session.
The chained check feeds each stage's observed output bytes into the next stage and compares the final scalar bitwise with the NumPy tree oracle.

```sh
python3 bench/problems/kernelbench_huber_loss/run.py --output outputs/huber-290/model
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_huber_loss/run.py --native \
  --output outputs/huber-290/native
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_huber_loss/run.py --native --smoke \
  --output outputs/huber-290/sanitized
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_huber_loss/term_check.py --output outputs/huber-290/term-check.json
```

The original-shape runner generates every input on the device from per-row-group seeds and writes no tensor to disk.
It applies the same checks as the MSE runner after each validated launch: bitwise stage outputs against the strict device tree oracle, a CPU NumPy cross-check of that oracle, the pinned criterion against the actual eager Model, regeneration of every input byte, allocation guards, inactive stage-1 outputs at 77 and 0 active row groups, and zero-activity later stages.
The device oracle also compares every element term with `smooth_l1_loss(reduction='none')`.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_huber_loss/experiment.py --output outputs/huber-290/full \
  --plans u16 --label confirmed --seed 20261024 --repetitions 40 --rounds 2
```

A plan `u<unroll>[-b<block>][-g<batch groups>]` sets the stage-1 schedule; `--tree g<groups>-l<lanes>-w<w1>x<w2>` selects another tree.
Every native phase holds `/tmp/kcert-gpu.lock` and uses physical GPU 1.
The runner measures every candidate alongside the actual eager Model and warmed `torch.compile(fullgraph=True)`, interleaved in matched resident device-event scopes.
The queued scope records the same events after a device busy-wait, which excludes host dispatch gaps from every operation.
Synchronized host latency is reported separately.
`compact.py` replaces encoded candidate bytes in run records with their digests before retention.

## Result

Status: the optimization target is met.
The registered schedule wins repeatably on GPU 1 over the faster PyTorch baseline, warmed `torch.compile`, at the original shape.
No compiler, proof or shared-layer file changed.

- KDV starting revision: `ab752a87` (`origin/main`). KernelBench revision `423217d9`, level 1 problem 96.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`. No other compute process used GPU 1 during the confirmed runs.
- Strict backend: CUDA 12.3, `--fmad=false`, no flush-to-zero or fast math.
- Build identity `0dc5e3872a5bf656d793e524fe7de649436a61f23d179e6ef1b7e66550dbfcf9`; native compiler executable SHA-256 `b1d2509d11c477e624d0995443b796ed0cf9e5a0f041b8099f7c4d0bc49cf07f`.

### Selected registered schedule

Each stage's history applies three existing registered passes: `index.narrow_readonly [32]` at the row fold, `loop.unroll_hint`, and `loop.map_output_folds_tiled` with `static_launch`.
A fresh process reconstructs each history from the original source and replays the exact emission.

| Stage | Unroll | Tiled mapping `[groups, block, tiles]` | Launch | Registers |
| --- | ---: | --- | --- | ---: |
| `partials` | 16 | `[128, 256, 32]` | 4096 × 256 | 42 |
| `sum1` | 16 | `[1, 256, 32]` | 32 × 256 | 32 |
| `sum2` | 16 | `[1, 128, 1]` | 1 × 128 | 32 |
| `mean` | 16 | `[1, 32, 1]` | 1 × 32 | 36 |

No stage uses spills, local memory or shared memory.
Stage 1 has 32 `LDG.E.128` loads in its unrolled row loop, 16 per input.
Per element it issues three `FADD`, two `FMUL`, two `FSETP` and one `FSEL`; the negations fold into `FADD` operands.
The complete operator reads 8 GiB in 4.738 ms, about 1.81 TB/s.
The selected emissions, replay records, build receipts, constructions and SASS are in evidence/selected.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).
Each sample brackets one complete operator: all four KDSL launches, or the complete PyTorch forward, including its returned-output allocation.

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **4.738048** ± 0.0049 | 10.147840 | 4.777984 ± 0.0062 | **1.0084×** |
| 20261024 | device events | 4.763648 ± 0.0083 | 10.286592 | 5.179392 ± 0.0574 | 1.0873× |
| 20261024 | synchronized host | 4.791968 | 10.302694 | 5.188913 | 1.0828× |
| 20261025 | queued device events | **4.737024** ± 0.0058 | 10.146816 | 4.772864 ± 0.0063 | **1.0076×** |
| 20261025 | device events | 4.756992 ± 0.0074 | 10.231808 | 5.071872 ± 0.0560 | 1.0662× |
| 20261025 | synchronized host | 4.774011 | 10.227317 | 5.048217 | 1.0574× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 0.8% over warmed `torch.compile`; the margin is about six queued standard deviations.
In the ordinary device-event scope, `torch.compile` also includes its host dispatch, so the margin is larger and more variable.
Eager PyTorch materializes the full-size loss tensor and is 2.1× slower.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, every stage output matches the strict device tree oracle bitwise: 1,048,576 partials, 8192 and 128 sums, and the scalar. All 2^30 element terms equal PyTorch's `smooth_l1_loss(reduction='none')` bitwise. The final scalar meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch, with differences of 2.24e-8 and 7.45e-9. |
| Oracle cross-check | The device oracle matches CPU NumPy bitwise on complete row groups 0, 64 and 127, and at every later stage. |
| Inputs, guards and inactive bytes | All 8,589,934,592 input bytes are regenerated and compared after every validated launch. Every allocation guard is unchanged. Stage-1 outputs beyond 77 and 0 active row groups, and zero-activity later stages, leave every poison byte unchanged. |
| Small complete callers | Modeled: 266 complete stage observations and 38 chained scalars over 2 trees and 19 families. Native: the same 266 stage callers on GPU 1. Initialized inputs, inactive outputs and guards are exact. NaN outputs are compared by class only in source-derived active arithmetic slots. |
| Element term | term-check.json: bitwise equal to PyTorch CUDA on every family and on 2 × 2^24 random and exponent-matched pairs. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 28 instrumented native stage callers (record). |
| Replay | Every stage history replays byte-identically in a fresh process, for small and original-shape sources. |

### Schedule search and losing trials

All screens use complete validation, 24 queued samples per operation and seed 20261024; values are queued medians, and warmed `torch.compile` takes 4.774 to 4.778 ms in each.

- Screen 0: stage-1 unroll 16, 32 and 64 take 4.735, 4.768 and 4.769 ms; unroll 32 at block 128 takes 4.775 ms. Unlike the MSE study, unroll 32 loses. In its SASS, ptxas issues loads only two rows ahead (33 registers); at unroll 16 it issues the first three rows together (42 registers).
- Screen 1: unroll 8 takes 4.768 ms, and 4.776 ms at block 128. Unroll 16 takes 4.732 ms, 4.738 ms at block 128 and 4.789 ms at block 512.
- Screen 2: unroll 4 takes 4.770 ms. Unroll 16 takes 4.738 ms, 4.746 ms at block 64, and 4.849 ms with two row groups per block (64 batch groups).
- Other tree: 256 row groups of 128 rows with widths `(16384,128)` take 4.749, 4.781 and 4.752 ms at unroll 16, unroll 32 and unroll 16 with block 128.

Unroll 16 at block 256 on the original tree is selected.
No new pass was needed, and no manual prototype was built.

## Boundaries

- Each stage is an exact registered refinement of its own source. The complete operator chains four independently admitted sources through caller buffers, and the host enqueues the launches in order on one stream. The chained small callers and the bitwise original-shape stage checks test this composition. It is not a single admitted source theorem.
- The tree's PyTorch correspondence is finite evidence plus the source-bound γ₁₃₄₀ bound above. No universal equivalence to PyTorch's reduction order is claimed. The element term's equality with PyTorch's CUDA expression is a property of the source formulation, checked on finite data, not a KDSL theorem.
- The source spells `p - t` as `p + t * (-1)` and `z - 0.5` as `z + (-0.5)` because public intake refuses `arith.subf`. Once #293 admits `subf`, the subtractions can be written directly. The rounded results are the same by IEEE 754 definition, and LLVM already folds the negations into `FADD` operands, so neither the numbers nor the emitted code are expected to change. The `-1` constant stays for the magnitude, so the registered schedule sites stay where they are.
- The pinned LLVM backend performs the 16-byte load combination, the negation folds and the removal of the division by 1, inside the existing external printer, compiler and device boundary. The stage-1 caller contract requires 16-byte alignment.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 8 GiB original-shape run.
