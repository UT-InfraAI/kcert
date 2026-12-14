# KernelBench FP32 depthwise 2D convolution

This study tracks [issue #269](https://github.com/ut-infraai/kcert/issues/269), part of wave 3 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
The pinned upstream model applies `nn.Conv2d(64, 64, 3, stride=1, padding=0, groups=64, bias=False)` to FP32 input `[16,64,512,512]` (1 GiB), giving output `[16,64,510,510]` (1,065,369,600 bytes).
[problem.json](problem.json) records the source, evaluator and MIT-license identities.
The pinned evaluator uses `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` for FP32.
It calls `set_seed(42)` before constructing the model, so the `[64,1,3,3]` weights are the default `nn.Conv2d` initialization after `torch.manual_seed(42)`.
TF32 is pinned off (`cudnn.allow_tf32` and `matmul.allow_tf32` are `False`).

## Source and numerical boundary

The [source](source.mlir) flattens batch and channel into a plane `p` and reads weight row `p mod 64`.
Output `(oh, ow)` of plane `p` is a nine-tap fold with a `+0` FP32 carry:
`acc = math.fma(w[kh,kw], x[p, oh+kh, ow+kw], acc)`, with `kh` outer and `kw` inner.
Each step rounds once (nearest-even); there is no reassociation, contraction change or fast-math flag.
The small checked capacity is 4 planes, 2 channels and a 5×6 plane. [workload.py](workload.py) generates the original shape with the same source structure and caller conditions.
The [contract](contract.json) permits every plane prefix, from 0 to the capacity. It specifies initialized readonly input and weight views, which may alias each other, and a writable output separated from both. Input values are unrestricted.
The compact [witness](witness.json) uses zero active planes only to establish satisfiability.

This order is the order PyTorch uses.
For FP32, PyTorch 2.11 dispatches depthwise convolution to its native `conv_depthwise2d_forward_kernel` rather than to cuDNN (confirmed with the profiler).
That kernel accumulates `value += weight * input` from 0 in the same `(kh, kw)` order, and nvcc contracts each step to an FMA.
On both original-shape inputs below, eager and compiled PyTorch outputs are bitwise identical to the strict source trace.
In a separate two-batch probe, a separately rounded multiply and add differed from eager in 17.5 million of the 33.3 million output words.
The pinned `allclose` criterion is also checked. No universal equivalence to every PyTorch implementation is claimed.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p test_depthwise_conv2d_reference.py
python3 bench/problems/kernelbench_depthwise_conv2d/run.py --narrow --tiles 1 --output OUT/model
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_depthwise_conv2d/run.py --native --narrow --tiles 1 --output OUT/native
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  bench/problems/kernelbench_depthwise_conv2d/experiment.py --output OUT/full \
  --plans n-b1024-t1,n-t16 --label confirmed --seed 20261023 --repetitions 40 --rounds 2
```

The [reference](reference.py) is an independent integer-rational binary32 FMA oracle with IEEE rules for signed zeros, infinities and NaNs. The [local tests](../../../../../test/local/test_depthwise_conv2d_reference.py) check it on 40,000 random and narrow-exponent triples against host FP64 round-to-odd. They also check its two-rounding control against NumPy on 20,000 triples, along with exceptional cases and the package pins.
`run.py` checks 52 complete small callers per geometry (4×2×5×6 and 3×3×4×7) against that oracle, covering every byte of the input, weight, output and guards.
There are 13 value families: uniform, mixed signs, zeros, negative-zero products and weights, subnormals, infinities, opposite infinities, infinity × 0, NaN, overflow, cancellation and fused-rounding cases. Each family runs with 0, 1, capacity−1 and capacity active planes.
The uniform, mixed-sign, subnormal and fused-rounding families observe results that differ from a separate multiply and add.
The native run repeats every caller at pointer residues 0 and 4. NaN outputs are compared by class only.
The run also reconstructs the registered history in a fresh compiler session.
For the sanitizer, prefix the native command with `compute-sanitizer --tool memcheck --target-processes all --launch-timeout 0 --error-exitcode 99` and add `--smoke`.

`experiment.py` never writes the input to disk.
It fills each batch on the device with `torch.rand` from a seeded CUDA generator (seed + batch index), which is the upstream `get_inputs` distribution, and copies the pinned model weights into the resident weight buffer.
The strict oracle is computed on the device. For each tap it takes the exact FP64 product, applies FP64 TwoSum and round-to-odd, then rounds once to FP32, which gives a correctly rounded binary32 FMA chain.
It is cross-checked bitwise against CPU NumPy on three complete planes, and against the rational oracle on five sampled rows.
After every validated launch the runner checks:

- all outputs bitwise against the strict oracle (required for KDSL), and the pinned `allclose` against actual eager;
- every input byte, by regenerating each batch and comparing bitwise, and every weight byte;
- input and weight guards, and inactive output plus output guards (poison `0xA5`).

KDSL plans are also checked with 515 active planes (a partial batch) and with 0 active planes.
Timing uses the shared resident harness with matched device-event scopes: eager and warmed `torch.compile(fullgraph=True)` run the actual pinned model on the same resident input.
Every native phase holds `/tmp/kcert-gpu.lock` on physical GPU 1.

## Results

**Status: target met.** A registered exact schedule beats the faster of eager PyTorch and warmed `torch.compile` by 2.34× at the original shape. The result repeats in two fresh processes with different input seeds.
No compiler, proof or shared-layer file changed.

### Identities

- KDV starting revision: `56af9fe77d77508f1bc65398b0af0a6eda5c4cd8`.
- KernelBench `423217d9`, level 1 problem 82; upstream source SHA-256 `23578d4c…078f` (full hashes in [problem.json](problem.json)).
- Native public compiler `source_core` SHA-256 `2cab511def1f7a42fdaaa058cb42e24090376ca85b597223013f59d4b599a2dc`; build identity `c7864214498d5bff40fb3758bf2fa18d7c562bdc85df219b91e0945d7ca55b05`.
- Full-shape source SHA-256 `5552f162661428b41d7ba9438229ebded7435d9dab906666d8bf9a51b45c7279`.
- The selected cubin SHA-256 is `38e05a9c4cf428b48e050f12df78e39b4610a5fcafc5ea55fdcbc356ae56cc8b`, with receipt SHA-256 `8f5f0617…a2a6`; both confirmation processes verify it.
- Device: A100 80GB PCIe `GPU-REDACTED`, driver 580.178.04; torch `2.11.0+cu128`; CUDA 12.3 backend, `fp_contract=off`, no fast math.

### Intake and schedule

The public compiler admits the faithful source, including `math.fma` and the second readonly (weight) view, with no new capability.
The selected history consists of three registered passes:

1. `index.narrow_readonly` (i32) at the tap fold `[10,4,0]`;
2. `loop.unroll_hint` 9 at `[10,4,0]`;
3. `loop.map_output_folds_tiled` `[1024,1024,1]` with `static_launch` at the plane loop `[10]`.

It launches grid `[1024,1,1]` and block `[1024,1,1]`, one block per plane, using 30 registers and no spills, stack or shared memory.
The backend hoists the nine weight loads out of the position loop. Each output then costs one constant-divisor `mul.hi`, nine scalar loads, nine `fma.rn.f32` and one store (PTX).
Fresh-process replay reconstructs every candidate from the source and its history.

### Correctness gates

- The native small checks pass 104 complete callers on both the modeled source and candidate and on the A100, at two pointer residues, using the same plan shape (`[planes,4,1]`).
- Compute Sanitizer reports 0 errors across 24 instrumented callers.
- At the original shape, each confirmation validates 1024, 515 and 0 active planes. In every case the outputs match the strict oracle bitwise, all 1,073,741,824 input bytes and 2,304 weight bytes are unchanged, and inactive outputs and guards keep their poison value. The pinned `allclose` against eager holds, with a maximum difference of 0.
- Eager and compiled PyTorch outputs also match the strict trace bitwise (0 differing words).

### Performance

Matched resident device-event medians, 80 interleaved samples per operation (2 rounds × 40, with 5 warmups per round):

| Seed | Selected KDSL (ms) | Control `n-t16` (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster baseline |
| --- | ---: | ---: | ---: | ---: | ---: |
| 20261023 | **1.785344** (sd 0.008) | 2.112512 | 4.193280 (sd 0.031) | 4.183040 (sd 0.031) | 2.343× |
| 20261024 | **1.788928** (sd 0.009) | 2.119680 | 4.230144 (sd 0.033) | 4.178432 (sd 0.032) | 2.336× |

Synchronized host medians are 1.794/1.802 ms for KDSL, against 4.198/4.246 ms for eager and 4.190/4.191 ms for compile.
Only the benchmark process was active on GPU 1 during either run (seed 20261023, seed 20261024).

Three screens cover 12 or 16 samples per operation. Every plan passes the same complete validation. The label is `[n-]b<block>-t<tiles>`, where `n` marks i32 narrowing. Every plan uses 1024 plane groups and unroll 9 unless noted.

| Plan | Median (ms) |
| --- | ---: |
| **n-b1024-t1** | **1.785** |
| n-b1024-t1, no unroll hint (identical PTX) | 1.784 |
| b1024-t1 (no narrowing) | 1.818 |
| n-b256-t2 / t4 / t8 / t16 / t32 / t64 | 1.878 / 1.966 / 2.171 / 2.120 / 2.106 / 2.082 |
| n-b256-t1 / t3 / t1016 | 2.202 / 2.459 / 2.153 |
| n-b512-t1 / t2 / t4 / t8 | 1.901 / 1.946 / 2.152 / 2.113 |
| n-b640-t1, n-b768-t1 | 1.889, 1.959 |
| n-b1024-t2 / t4 | 1.995 / 1.963 |
| n-b128-t8 / t32 | 1.967 / 2.143 |
| t16 / t4 (no narrowing, b256) | 2.169 / 2.274 |
| n-b256-t16 with 512 / 256 plane groups | 3.040 / 3.292 |
| eager / compile | 4.217–4.301 / 4.241–4.324 |

Raw records: initial (the two `t16` plans), screen1, screen2 and screen3. The selected emission, replay, construction and build receipt are also kept.

The selected kernel moves 2.14 GB in 1.785 ms, about 1.20 TB/s, against roughly 0.51 TB/s for PyTorch's native depthwise kernel.
Further gains would need input reuse across neighbouring outputs (register or shared tiles) or vector transport. No registered pass provides either for this fold today; such a pass belongs with the shared tiling work in #252.

The original input and oracle exist only in device memory. Scratch outputs were kept under `<outputs>/issue-269/` and deleted after the evidence was copied.
