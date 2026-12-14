# KernelBench FP32 middle-dimension mean

This study tracks [issue #266](https://github.com/ut-infraai/kcert/issues/266), part of wave 3 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model computes `torch.mean(x, dim=1)` on FP32 input `[128,4096,4095]`.
The input occupies 8,587,837,440 bytes and the output shape is `[128,4095]` (524,160 elements).
[problem.json](problem.json) records source, evaluator and MIT-license identities.
The pinned evaluator uses `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` for FP32, with `equal_nan=False`.

## Source and numerical boundary

The [source](source.mlir) reuses the [sum study](../sum_reduction/README.md) (#237): two independent output loops, a positive-zero FP32 carry and strict additions in increasing row order.
After the fold, one strict `arith.divf` divides by the row count, using the shared FP32 division proof from #159/#160.
Dropping `keepdim` changes only the logical output shape; the row-major output storage is the same.
The small checked capacity is `[2,4,5]`. [workload.py](workload.py) generates the original shape with the same source structure and caller conditions.
The [contract](contract.json) permits zero through two active batches for the small fixture. It specifies an initialized readonly input, a disjoint writable output and no restrictions on input values.
The compact [witness](witness.json) uses zero active batches only to establish satisfiability.

No floating reassociation, reciprocal substitution in the source, dtype narrowing or fast-math flag is introduced.
The selected backend output multiplies by `0x39800000` (2^-12) in place of dividing by 4096. For a power-of-two divisor the two operations give identical correctly rounded results, subnormals included. The native small callers check subnormal quotient rounding directly.
PyTorch's CUDA reduction uses a different addition tree. Finite comparison with the actual pinned model is recorded separately from the KDSL source-refinement proof.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
python3 bench/problems/kernelbench_mean_reduction/run.py --narrow --unroll 16 --output OUT/model
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_mean_reduction/run.py --native --narrow --unroll 16 --output OUT/native
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_mean_reduction/experiment.py --output OUT/full \
  --plans narrow-u16 --label confirmed --seed 20261023 --repetitions 40 --rounds 2
```

`run.py` checks 84 complete small callers per plan against an independent NumPy oracle that rounds to FP32 after each addition and after the division. The cases cover signed zeros, subnormal quotient rounding and underflow, overflowing sums, infinities, NaNs, cancellation, mixed magnitudes, singleton reductions, odd column tails and inactive outputs. It also reconstructs the registered history in a fresh compiler session.
For the sanitizer, prefix `compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 --error-exitcode 99` and add `--smoke`.

`experiment.py` does not write the input to disk. It allocates the resident caller buffers and fills each batch on the device with `torch.rand` from a seeded CUDA generator (seed + batch index), which is the upstream `get_inputs` distribution.
The strict oracle is also computed on the device: one FP32 `add_` per increasing row, then elementwise FP32 true division. It is cross-checked bitwise against CPU NumPy for three complete batches. An FP64 diagnostic accompanies it.
After every validated launch, the runner checks:

- all 524,160 outputs bitwise against the strict oracle (KDSL only), and the pinned `allclose` against the actual eager model;
- every input byte, by regenerating each batch and comparing bitwise;
- input guards, and inactive output plus output guards (the poison value `0xA5`).

KDSL plans are also checked with 77 and 0 active batches. Timing uses the shared resident harness with matched device-event scopes, in which eager and warmed `torch.compile` run the actual pinned model on the same resident input.
Every native phase holds `/tmp/kcert-gpu.lock` on physical GPU 1.

## Results

Status: target met on GPU 1. A registered exact schedule beats the faster of eager PyTorch and warmed `torch.compile` at the original shape, in two fresh processes with different input seeds.
No compiler, proof or shared-layer file changed.

### Identities

- KDV starting revision: `56af9fe77d77508f1bc65398b0af0a6eda5c4cd8`.
- KernelBench `423217d9`, level 1 problem 48. The upstream source and evaluator hashes are in [problem.json](problem.json).
- Native public compiler `source_core` SHA-256 `f31e9e2d6d1032c4902377a5b78076f8101155aea648775382a7519d52716297`; build identity `c7864214498d5bff40fb3758bf2fa18d7c562bdc85df219b91e0945d7ca55b05`.
- Full-shape source SHA-256 `654d005b7897a1ccc6e7dc2c4326dfab87509ac73a7d6a4fd3f2a87df6dda1a5`. The selected cubin SHA-256 is `2977ade9aca78555671d3f2d428cb07e4ac7e32a445209194b9d0acfc698bd5a` in both confirmation processes.
- Device: A100 80GB PCIe `GPU-REDACTED`; torch `2.11.0+cu128`; CUDA 12.3 backend, `fp_contract=off`, no flush-to-zero or fast math.

### Intake and schedule

The faithful source, including `arith.divf`, is admitted by the public compiler and needs no new capability.
The selected history consists of three registered passes:

1. `index.narrow_readonly` (i32) at the row fold `[7,2,0]`;
2. `loop.unroll_hint` 16 at `[7,2,0]`;
3. `loop.map_output_folds_tiled` `[128,256,16]` with `static_launch` at `[7]`.

This is the history selected for #237, with site paths shifted by the extra divisor constant.
It launches grid `[2048,1,1]` and block `[256,1,1]`, using 48 registers and no spills, stack or shared memory.
Each chunk has 16 scalar loads and 16 ordered `add.rn.f32`, followed by one exact `mul.rn.f32` by 2^-12 per output.
Fresh-process replay reconstructs every candidate from source and history.

### Correctness gates

- Modeled and native small checks pass 84 complete callers each (rows 4 and 1; 14 value families; 0/1/2 active batches). They match every input, output, inactive and guard byte against the independent NumPy oracle; NaNs are compared by class only.
- Compute Sanitizer reports 0 errors across 18 instrumented callers.
- At the original shape, each confirmation validates 128, 77 and 0 active batches. Every check passes: the outputs match the strict oracle bitwise; all 8,587,837,440 input bytes match after each launch; inactive outputs and guards keep their poison value; and the pinned `allclose` against actual eager PyTorch holds.
- The maximum difference against eager is 2.09e-6. The strict trace differs from FP64 by at most 2.11e-6 absolute (4.29e-6 relative). Eager and compiled PyTorch differ from the strict trace in about 502k of 524,160 words, since they use a different tree, but both pass the criterion.

### Performance

Matched resident device-event medians, 80 interleaved samples per operation (2 rounds × 40, with 5 warmups per round):

| Seed | Selected KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster baseline |
| --- | ---: | ---: | ---: | ---: |
| 20261023 | **5.422080** (sd 0.010) | 5.506560 (sd 0.026) | 5.661696 (sd 0.111) | 1.0156× |
| 20261024 | **5.421056** (sd 0.011) | 5.501440 (sd 0.033) | 5.654528 (sd 0.104) | 1.0148× |

Synchronized host medians are 5.435/5.436 ms for KDSL, against 5.518/5.514 ms for eager.
No other process was active on GPU 1 during either run (seed 20261023, seed 20261024).

The two screens below cover 36 samples per operation. Every plan passes the same complete validation.

| Plan | Median (ms) |
| --- | ---: |
| tiled, no hint | 6.454 |
| narrow, unroll 8 | 6.230 |
| **narrow, unroll 16** | **5.415** |
| narrow, unroll 24 | 5.457 |
| narrow, unroll 32 (80 registers) | 5.737 |
| narrow, unroll 16, block 64 / 128 / 512 | 5.641 / 5.498 / 6.304 |
| narrow, unroll 16, batch groups 64 / 43 / 32 | 6.500 / 6.648 / 6.511 |
| eager / compile | 5.509–5.515 / 5.694–5.746 |

Raw records: screen and screen2. The selected emission, PTX, replay, construction and build receipt are retained.

The margin is small, about 1.5%, but it is consistent with #237. The kernel reaches about 1.58 TB/s. Further gains would need a different reduction tree or a change in work distribution: a tree change needs a numerical policy under #243; the batch-group and block-size screens did not improve on the selected plan.

The original input and oracles exist only in device memory. Scratch outputs were kept under `<outputs>/issue-266/` and deleted after the evidence was copied.
