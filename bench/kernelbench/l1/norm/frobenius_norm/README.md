# KernelBench FP32 Frobenius normalization

This study tracks [issue #287](https://github.com/ut-infraai/kcert/issues/287), part of round 4 in [tracker #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `x / torch.norm(x, p='fro')`.
`x` is contiguous FP32 `[112, 64, 512, 512]`: 1,879,048,192 elements, 7 GiB in and 7 GiB out.
[problem.json](problem.json) records the source, evaluator and MIT-license identities.
The pinned evaluator compares FP32 outputs with `torch.allclose(atol=1e-4, rtol=1e-4)`.

## A fixed chain of sources

Public KDSL intake accepts one kernel function and one launch per source.
The operator needs a grid-wide reduction before any output can be written, so this package writes it as five ordinary sources.
Each source is admitted unchanged and receives its own registered schedule and receipt.
Each stage reads complete, initialized outputs of earlier stages as readonly inputs.
The reduction views the flat input as `[57344, 32768]` and reuses the fixed tree of the [hinge-loss study](../../pool_reduce/hinge_loss/README.md) (#268).

| Stage | Source | Original capacity | Computation |
| --- | --- | --- | --- |
| `partials` | [sum of squares](stages/partials/source.mlir) | 224 row groups × 8192 packets | Zero-initialized fold of 1024 squares `x*x`: 256 rows, and four adjacent columns in each row |
| `sum1` | #237 [sum source](../../pool_reduce/sum_reduction/workload.py), one batch | `[224, 8192]` | Increasing-row fold of 224 partials per column |
| `sum2` | #237 sum source, one batch | `[64, 128]` | Increasing-row fold of 64 sums per column |
| `norm` | [norm stage](stages/norm/source.mlir) | 128 | Increasing fold of 128 sums, then one strict FP32 `math.sqrt` (#250) |
| `normalize` | [division stage](stages/normalize/source.mlir) | 1,879,048,192 | `x[i] / norm[0]` for every active `i` |

The [workload generator](workload.py) produces every stage at any tree shape, including the small checked trees.
The division stage has the form of the #5 matrix-scalar source: the norm is a runtime one-element readonly view, read in each iteration, and is not a compile-time constant.
Every multiplication, addition, the square root and each division is one nearest-even FP32 operation fixed by the source.
No pass changes any operation order, and no fast-math flag is used.
The stage-1 contract requires a 16-byte aligned `x` view; the division stage requires only 4-byte alignment.

## Numerical boundary

The upstream operator does not specify a reduction tree.
KDSL proves each stage exact against its own source.
The accepted tree must have a source-bound worst-case relative error below the evaluator's `rtol`.
Every square is nonnegative.
Each leaf-to-root path has at most 1023 + 223 + 63 + 127 = 1436 rounded additions.
In the absence of overflow and underflow, the tree sum is within γ₁₄₃₆ = 1436u/(1−1436u) < 8.56e-5 relative of the exact sum of the same rounded squares (u = 2^-24).
The rounded squares, the square root and the final division add a few u, so every normal output is within 4.5e-5 relative of `x / ||x||_F`.
Agreement with PyTorch's own, unspecified reduction remains a finite measurement and an external premise; see [#243](https://github.com/ut-infraai/kcert/issues/243).
On the two original-shape seeds the KDSL norm differs from an FP64 norm by 1.2e-7 and 3.3e-9 relative.
On seed 20261024 it is two ulps from PyTorch's norm, and the largest output difference from actual eager PyTorch is 7.3e-12 absolute.
On seed 20261025 it equals PyTorch's norm, and every output is bitwise equal to eager PyTorch.

## Reproduce

Build the proofs and both public compilers from this checkout with the [reproduction guide](../../../../../docs/REPRODUCTION_GUIDE.md).
On a100-host:

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
```

Small complete checks cover two trees and 14 input families.
The families include the upstream distribution, mixed signs, signed zeros, one nonzero element, subnormals, underflowing, rounded and overflowing squares, varying magnitudes, infinities and NaNs of both signs.
They cover every stage-1 active row-group count, zero-activity later stages, 12 active counts of the division stage, inactive threads and threads that own several packets.
Ten further divisors check the division stage alone: zero of both signs, infinity, NaN, a subnormal, a negative value and finite values.
Native division cases also run at pointer residues 0, 4 and 12 modulo 16.
Each stage is replayed in a fresh session.
The chained check feeds each stage's observed output bytes into the next stage and compares the complete normalized output bitwise with the NumPy oracle.

```sh
python3 bench/problems/kernelbench_frobenius_norm/run.py --output outputs/frobenius-287/model
CUDA_VISIBLE_DEVICES=1 python3 bench/problems/kernelbench_frobenius_norm/run.py --native \
  --output outputs/frobenius-287/native
CUDA_VISIBLE_DEVICES=1 compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 \
  --error-exitcode 99 python3 bench/problems/kernelbench_frobenius_norm/run.py --native --smoke \
  --output outputs/frobenius-287/sanitized
```

The original-shape runner generates the input on the device from per-row-block seeds and writes no tensor to disk.
After each validated launch it checks the following:

- every reduction stage output matches the strict device tree oracle bitwise;
- all 1,879,048,192 outputs match the strict device division by the oracle norm bitwise, compared in chunks of 2^26 elements;
- the device oracle matches CPU NumPy bitwise on sampled complete row groups, at every later stage and for the division of the sampled row groups;
- every output meets the pinned criterion against the actual eager Model;
- every input byte is regenerated and compared;
- every allocation guard is unchanged;
- inactive stage-1 outputs at 77 and 0 active row groups are unchanged;
- zero-activity later reduction stages write no output byte;
- the division stage leaves the 37 inactive trailing outputs, and every output at zero activity, unchanged.

```sh
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_frobenius_norm/experiment.py --output outputs/frobenius-287/full \
  --plans u8 --label confirmed --seed 20261024 --repetitions 40 --rounds 2
```

Every native phase holds `/tmp/kcert-gpu.lock` and uses physical GPU 1.
The runner measures every candidate alongside the actual eager Model and warmed `torch.compile`, interleaved in matched resident device-event scopes.
The queued scope records the same events after a device busy-wait, which excludes host dispatch gaps from every operation.
Synchronized host latency is reported separately.
`--stage-times` also times each stage launch alone.
`compact.py` replaces encoded candidate bytes in run records with their digests before retention.

## Result

Status: the optimization target is met.
The registered schedule wins repeatably on GPU 1 over the faster PyTorch baseline, warmed `torch.compile`, at the original shape.
No compiler, proof or shared-layer file changed.

- KDV starting revision: `a7808788` (`origin/main`). KernelBench revision `423217d9`, level 1 problem 37.
- Device: A100 80GB PCIe, physical GPU 1 (`GPU-REDACTED`), driver 580.178.04, torch `2.11.0+cu128`.
- Strict backend: CUDA 12.3, `--fmad=false`, no flush-to-zero or fast math.
- Build identity `98175dd77c36878c1e3a303ecdec971567fb73edb5121243f7b95cf71bf07c02`; native compiler executable SHA-256 `df115248152e6b6c3f03147f25b1575b8bb0fecb8414d9aba8a104f0b91f1b25`.

### Selected registered schedule

Each reduction stage applies the hinge-loss pass history: `index.narrow_readonly [32]` at the row fold, `loop.unroll_hint`, and `loop.map_output_folds_tiled` with `static_launch`.
The division stage applies `loop.parallelize` and width-four `loop.vectorize`, as in the #5 and #30 studies.
A fresh process reconstructs each history from the original source and replays the exact emission.

| Stage | Passes | Launch | Registers |
| --- | --- | --- | ---: |
| `partials` | narrow, unroll 8, tiled `[224, 256, 32]` | 7168 × 256 | 32 |
| `sum1` | narrow, unroll 16, tiled `[1, 256, 32]` | 32 × 256 | 32 |
| `sum2` | narrow, unroll 16, tiled `[1, 128, 1]` | 1 × 128 | 32 |
| `norm` | narrow, unroll 16, tiled `[1, 32, 1]` | 1 × 32 | 36 |
| `normalize` | parallelize `[458752, 1024]`, vectorize 4 | 458752 × 1024 | 30 |

No stage uses spills, local memory or shared memory.
The selected emissions, replay records, build receipts, constructions and SASS are in evidence/selected.
Stage 1 has eight `LDG.E.128` loads in its unrolled row loop and takes 4.138 ms alone, about 1.82 TB/s.
The norm stage emits `sqrt.rn.f32`.
The division stage loads the norm once per thread and uses one `LDG.E.128`, four `div.rn.f32` and one `STG.E.128` per packet, with the original alignment fallback and scalar tail.
It takes 8.828 ms alone, about 1.70 TB/s for 14 GiB of traffic.
The three middle stages add about 16 µs.

### Original-shape timing

Each run has 80 interleaved samples per operation and scope (2 rounds of 40, 5 warmups per round).
Each sample brackets one complete operator: all five KDSL launches, or the complete PyTorch forward, including its returned-output allocation.

| Seed | Scope | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster |
| --- | --- | ---: | ---: | ---: | ---: |
| 20261024 | queued device events | **12.979200** ± 0.0079 | 14.460416 | 13.138944 ± 0.0114 | **1.0123×** |
| 20261024 | device events | 12.990464 ± 0.0127 | 14.615552 | 13.340160 ± 0.1291 | 1.0269× |
| 20261024 | synchronized host | 13.003612 | 14.631251 | 13.350771 | 1.0267× |
| 20261025 | queued device events | **12.984320** ± 0.0072 | 14.440448 | 13.130752 ± 0.0101 | **1.0113×** |
| 20261025 | device events | 12.997632 ± 0.0111 | 14.582272 | 13.342208 ± 0.1013 | 1.0265× |
| 20261025 | synchronized host | 13.010215 | 14.607325 | 13.357992 | 1.0267× |

Values are medians, with the standard deviation after ±.
The queued scope gives the conservative margin, about 1.2% over warmed `torch.compile`.
In this scope the KDSL maximum sample is below the `torch.compile` minimum sample on both seeds.
In the ordinary device-event scope, `torch.compile` also includes its host dispatch, so the margin is larger and more variable.
Eager PyTorch runs a separate norm and division and is about 11% slower.
Seed 20261024 and seed 20261025 retain all raw samples, device conditions, validations and plan records.

### Correctness gates

| Gate | Evidence |
| --- | --- |
| Original-shape outputs | For both seeds, every stage output matches the strict device oracle bitwise: 1,835,008 partials, 8192 and 128 sums, the norm, and all 1,879,048,192 normalized outputs. Every output meets `allclose(atol=rtol=1e-4)` against actual eager PyTorch; the largest absolute difference is 7.3e-12 on seed 20261024, and every output is bitwise equal to eager on seed 20261025. |
| Oracle cross-check | The device oracle matches CPU NumPy bitwise on complete row groups 0, 112 and 223, at every later stage, and for the division of those row groups. |
| Inputs, guards and inactive bytes | All 7,516,192,768 input bytes are regenerated and compared after every validated launch. Every allocation guard is unchanged. Stage-1 outputs beyond 77 and 0 active row groups, zero-activity later reduction stages, and division outputs beyond 1,879,048,155 and 0 active elements leave every poison byte unchanged. |
| Small complete callers | Modeled: 572 complete stage observations and 28 chained outputs over 2 trees and 14 families. Native: the same 572 stage callers on GPU 1, in 700 launches including the division pointer residues. Initialized inputs, inactive outputs and guards are exact. NaN outputs are compared by class only in source-derived active arithmetic slots. |
| Memory safety | Compute Sanitizer memcheck reports 0 errors on 52 instrumented native stage launches (40 callers) of both trees (record). |
| Replay | Every stage history replays byte-identically in a fresh process, for small and original-shape sources. |

### Schedule search and losing trials

Screen 1 and screen 2 compared plans with complete validation, 24 samples each.
Screen 2 also timed each stage alone.

| Plan | Change from the selected plan | Queued (ms) | Stage 1 alone (ms) | Division alone (ms) |
| --- | --- | ---: | ---: | ---: |
| `u8` | selected | 12.982 | 4.138 | 8.828 |
| `u4`, `u16` | stage-1 unroll 4 or 16 | 12.984, 12.981 | 4.138, 4.135 | 8.830, 8.833 |
| `u8-b128`, `u8-b512` | stage-1 block width 128 or 512 | 12.984, 12.984 | 4.141, 4.141 | 8.832, 8.831 |
| `u8-n917504x512` | division blocks of 512 threads | 13.049 | 4.141 | 8.889 |
| `u8-n229376x1024` | two division packets per thread | 13.168 | 4.138 | 9.008 |
| `u8-n1835008x256` (screen 1) | division blocks of 256 threads | 13.051 | — | — |

Stage-1 unroll and block width do not matter within 0.03%.
The division stage is fastest with one width-four packet per thread in 1024-thread blocks.
The stage-1 tree is the hinge-loss tree with 224 instead of 128 row groups; its block count and per-block work match the hinge-loss stage.
No hand-edited prototype was needed: the existing registered passes reach about 1.70–1.82 TB/s in both large stages.
No capability issue was required.

### Boundaries

- Each stage is an exact registered refinement of its own source. The complete operator chains five independently admitted sources through caller buffers, and the host enqueues the launches in order on one stream. The chained small callers and the bitwise original-shape stage checks test this composition. It is not a single admitted source theorem.
- The tree's PyTorch correspondence is finite evidence plus the source-bound γ₁₄₃₆ bound above. No universal equivalence to PyTorch's reduction order is claimed.
- The pinned LLVM backend performs the 16-byte load combination in stage 1, inside the existing external printer, compiler and device boundary. The stage-1 caller contract requires 16-byte alignment.
- Sanitizer coverage is bounded to small callers. The complete byte comparisons above check the 7 GiB original-shape run.
