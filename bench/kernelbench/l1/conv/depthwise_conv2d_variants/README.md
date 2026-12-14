# KernelBench FP32 depthwise 2D convolution variants (#83, #84, #85)

This study tracks [issue #308](https://github.com/ut-infraai/kcert/issues/308), part of round 5 of [campaign #264](https://github.com/ut-infraai/kcert/issues/264).
It generalizes the completed [#82 package](../depthwise_conv2d/README.md) from 3×3 to KH×KW kernels. One shared package holds three problem directories:

| Level 1 | Directory | Input (FP32) | Weight | Output | Taps |
|---|---|---|---|---|---:|
| #83 | [l1_83](l1_83) | `[64,8,512,512]` (512 MiB) | `[8,1,3,1]` | `[64,8,510,512]` | 3 |
| #84 | [l1_84](l1_84) | `[64,128,256,512]` (4 GiB) | `[128,1,3,3]` | `[64,128,254,510]` | 9 |
| #85 | [l1_85](l1_85) | `[32,128,128,256]` (512 MiB) | `[128,1,3,7]` | `[32,128,126,250]` | 21 |

All three use stride 1, padding 0, dilation 1, no bias and `groups = in_channels`.
Each `problem.json` records the upstream source, evaluator and MIT-license hashes at KernelBench `423217d9`.
The pinned evaluator uses `torch.allclose(reference, candidate, atol=1e-4, rtol=1e-4)` for FP32 and calls `set_seed(42)` before constructing the model. TF32 is off.

## Source and numerical boundary

[workload.py](workload.py) generates each source with the #82 structure: batch and channel flatten into a plane `p`, which reads weight row `p mod C`.
Each output is a KH·KW-tap fold with a `+0` FP32 carry: `acc = math.fma(w[kh,kw], x[p, oh+kh, ow+kw], acc)`, with `kh` outer and `kw` inner.
Each step rounds once (nearest-even); there is no reassociation, contraction change or fast-math flag.
Only the tap count, kernel width and plane geometry differ between variants, so the site paths (`[10]` plane loop, `[10,4,0]` tap fold) are the same as #82.
The checked small capacity is 4 planes, 2 channels and a `(KH+2)×(KW+3)` plane. The contract permits every plane prefix up to capacity, with initialized readonly input and weight views and a writable output separated from both. The witness uses zero active planes.

PyTorch 2.11 dispatches all three FP32 shapes to its native depthwise kernel, not cuDNN (profiler): `conv_depthwise2d_forward_kernel<3>` for #84 and `conv_depthwise2d_forward_kernel_generic` for #83 and #85.
Both kernels accumulate `value += weight * input` from 0 in the same `(kh, kw)` order, and nvcc contracts each step to an FMA.
Warmed `torch.compile` instead converts to channels-last with two Triton copies around cuDNN `conv2d_grouped_direct_kernel`.
On every original-shape input below, eager and compiled outputs match the strict source trace bitwise (0 differing words).
No universal equivalence to every PyTorch implementation is claimed. The pinned `allclose` criterion is also checked.

## Reproduce

```sh
. <toolchain>/hosts/a100-host/activate
make proof -j16
python3 extract/build_public.py
python3 extract/build_public.py --backend native
PYTHONPATH=. python3 -m unittest discover -s test/local -p 'test_depthwise_conv2d*.py'
P=bench/problems/kernelbench_depthwise_conv2d_variants
python3 $P/run.py --variant 85 --narrow --tiles 1 --output OUT/model-85
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  $P/run.py --variant 83 --narrow --tiles 8 --native --output OUT/native-83
CUDA_VISIBLE_DEVICES=1 <workspace>/alpha-evolve-sparsity/venv/bin/python \
  $P/experiment.py --variant 84 --output OUT/full-84 --plans n-b1024-t1,n-b256-t1 \
  --label confirmed --seed 20261023 --repetitions 40 --rounds 2
```

The [reference](reference.py) reuses the #82 integer-rational binary32 FMA (IEEE signed zeros, infinities and NaNs) and generalizes only the window.
The [local tests](../../../../../test/local/test_depthwise_conv2d_variants_reference.py) check it against the #82 3×3 oracle, check asymmetric window order and channel mapping, check the device-oracle NumPy trace against it for all three kernels, and check the package pins.
`run.py` uses the #82 value families (uniform, mixed signs, zeros, negative-zero products and weights, subnormals, infinities, opposite infinities, infinity × 0, NaN, overflow, cancellation and fused rounding) with 0, 1, capacity−1 and capacity active planes.
It checks 52 complete callers per geometry and two geometries per variant against the oracle, covering every byte of the input, weight, output and guards, on the modeled source and the candidate.
The native run repeats every caller on the A100 at pointer residues 0 and 4; NaN outputs are compared by class only.
Every candidate is also reconstructed from source and history in a fresh compiler session.

experiment.py reuses the #82 harness. It never writes the input to disk: each batch is filled on the device with `torch.rand` from a seeded CUDA generator (seed + batch index), and the pinned model weights are copied into the resident weight buffer.
The strict oracle is computed on the device per tap with an exact FP64 product, FP64 TwoSum and round-to-odd, then one FP32 rounding. It is cross-checked bitwise against CPU NumPy on three complete planes and against the rational oracle on five sampled rows.
After every validated launch the runner checks:

- all outputs bitwise against the strict oracle (required for KDSL), and the pinned `allclose` against actual eager;
- every input byte, by regenerating each batch and comparing bitwise, and every weight byte;
- input and weight guards, and inactive output plus output guards (poison `0xA5`).

KDSL plans are also checked with a partial count (half the planes plus 3, which is not a batch multiple) and with 0 active planes.
Timing uses the shared resident harness with matched device-event scopes. Eager and warmed `torch.compile(fullgraph=True)` run the actual pinned model on the same resident input.
Every native phase holds `/tmp/kcert-gpu.lock` on physical GPU 1.
Plan labels are `[n-]b<block>-t<tiles>`, where `n` marks i32 narrowing. Every plan maps one plane group per plane and unrolls the full tap count.

## Results

**Status: target met for all three variants.** A registered exact schedule beats the faster of eager PyTorch and warmed `torch.compile` at each original shape, by 3.09×, 2.50× and 3.94×. Each result repeats in two fresh processes with different input seeds.
No compiler, proof or shared-layer file changed.

### Identities

- KDV starting revision: `30ffc9e9a8a23124574bee7121a217f343a901f3`.
- Native public compiler `source_core` SHA-256 `bd2778c9316912c93c5e3fa70f35857e660d7d4ef4e9987f1003e25b4ddb03f4`; build identity `038cc4f4acd2026dbd05e9453975fd9cd62d917a81ccf3c40bca6a8cb91e4af3`.
- Device: A100 80GB PCIe `GPU-REDACTED`, driver 580.178.04; torch `2.11.0+cu128`; CUDA 12.3 backend, `fp_contract=off`, no fast math.

| Variant | Full-shape source SHA-256 | Selected cubin SHA-256 | Receipt SHA-256 |
|---|---|---|---|
| #83 | `c3261703…e8566` | `3ea3bb1c4a913db391ec49774c47f48c4a4b415a5f3396022ba89674b67e95d0` | `250673ab…94501` |
| #84 | `bc8176fc…daa08` | `f45e0779d5fcddc51c5086f21cc5bb534cd3e78cf6b1118aa082433f6e178143` | `ba6652bb…52d6a` |
| #85 | `aeb7cec1…b1835` | `8ed73f5fbeaf66e71215f5ab56a213c155a2234a0e9aac143dc1f3f3be0bef3a` | `a07e79d5…02292` |

Full hashes are in each `evidence/selected-construction.json.gz` and `evidence/selected-build.json.gz`. Both confirmation processes verify the selected receipt.

### Intake and schedule

The public compiler admits all three faithful sources with no new capability. Each selected history uses the #275 passes:

1. `index.narrow_readonly` (i32) at the tap fold `[10,4,0]`;
2. `loop.unroll_hint` with the tap count (3, 9 or 21) at `[10,4,0]`;
3. `loop.map_output_folds_tiled` `[planes, block, tiles]` with `static_launch` at the plane loop `[10]`.

| Variant | Geometry | Grid × block | Registers | PTX per output |
|---|---|---|---:|---|
| #83 | `[512,1024,8]` | 4096 × 1024 | 22 | 3 `fma.rn.f32`, shift-only index split (width 512) |
| #84 | `[8192,1024,1]` | 8192 × 1024 | 30 | 9 `fma.rn.f32`, one constant-divisor `mul.hi` |
| #85 | `[4096,256,1]` | 4096 × 256 | 40 | 21 `fma.rn.f32` |

No variant uses spills, stack or shared memory. #83 has only 512 planes, so 8 column tiles per plane fill the device; #85 has 31,500 outputs per plane and prefers 256-thread blocks.
Selected emissions and PTX are in each `evidence/selected-candidate.mlir` and `evidence/selected-candidate.ptx.txt`.

### Correctness gates

- Native small checks pass 104 complete callers per variant on the modeled source, the candidate and the A100 at two pointer residues, with the selected tile count (`[planes,4,tiles]`). For #83 they also pass with 1 tile.
- Compute Sanitizer memcheck reports 0 errors on 24 instrumented callers per variant (`evidence/memcheck.log`).
- At each original shape, each confirmation validates full, partial and 0 active planes: outputs match the strict oracle bitwise; all input and weight bytes are unchanged; inactive outputs and guards keep their poison value. The pinned `allclose` against eager holds, with a maximum difference of 0.

### Performance

Matched resident device-event medians, 80 interleaved samples per operation (2 rounds × 40, with 5 warmups per round). Only the benchmark process was active on GPU 1 in every run.

| Variant | Seed | Selected KDSL (ms) | Control (ms) | Eager (ms) | `torch.compile` (ms) | Speedup over faster baseline |
|---|---|---:|---:|---:|---:|---:|
| #83 | 20261023 | **0.762368** (sd 0.020) | 0.850944 (`n-b1024-t1`) | 2.358784 | 5.016064 | 3.094× |
| #83 | 20261024 | **0.756224** (sd 0.020) | 0.855040 | 2.362368 | 4.993024 | 3.124× |
| #84 | 20261023 | **6.774784** (sd 0.027) | 6.899200 (`n-b256-t1`) | 17.035776 | 16.936448 | 2.500× |
| #84 | 20261024 | **6.787072** (sd 0.031) | 6.914048 | 17.206272 | 16.962049 | 2.499× |
| #85 | 20261023 | **0.967680** (sd 0.009) | 1.564672 (`n-b1024-t1`) | 3.835392 | 23.434752 | 3.963× |
| #85 | 20261024 | **0.974848** (sd 0.008) | 1.568768 | 3.840512 | 23.484928 | 3.940× |

Synchronized host medians follow the same order (KDSL / eager / compile): #83 0.772 / 2.363–2.375 / 5.00–5.03 ms; #84 6.786–6.816 / 17.06–17.23 / 16.94–16.97 ms; #85 0.982–1.000 / 3.83–3.87 / 23.45–23.53 ms.

Screens use 12 samples per operation, and every plan passes the same complete validation:

| Variant | Plan medians (ms) |
|---|---|
| #83 | **n-b1024-t8 0.761**; n-b256-t16 0.765; n-b256-t8 0.767; n-b1024-t4 0.770; n-b512-t8 0.774; n-b128-t16 0.784; n-b256-t4 0.822; n-b1024-t1 0.844; n-b512-t2 0.846; n-b256-t1 0.949 |
| #84 | **n-b1024-t1 6.755**; n-b512-t1 6.815; b1024-t1 (no narrowing) 6.860; n-b256-t1 6.887; n-b768-t1 7.419; n-b512-t2 7.438; n-b1024-t2 7.814 |
| #85 | **n-b256-t1 0.962**; n-b192-t1 0.962; n-b384-t1 0.965; n-b512-t1 0.989; n-b128-t1 0.997; n-b256-t2 1.093; n-b256-t1 without unroll hint 1.530; n-b1024-t1 1.555; b1024-t1 (no narrowing) 1.987 |

**Revalidation on current main.** After rebasing onto `7714bb11`, which adds #313, #316 and #321, the rebuilt compiler has `source_core` SHA-256 `a28042df…df9aa` and build identity `8de68ff4…739da`. Small model checks pass, and the full-shape run repeats with seed 20261023 (`evidence/revalidated-seed20261023.json.gz`). The selected cubins are byte-identical to those above. All validations pass, with outputs bitwise equal to the strict trace.

| Variant | KDSL (ms) | Eager (ms) | `torch.compile` (ms) | Speedup |
|---|---:|---:|---:|---:|
| #83 | 0.752128 | 2.333184 | 4.913664 | 3.102× |
| #84 | 6.779904 | 17.057281 | 16.715776 | 2.465× |
| #85 | 0.959488 | 3.698688 | 23.237632 | 3.855× |

Raw records are `evidence/screen1.json.gz`, `evidence/screen2.json.gz` and `evidence/confirmed-seed*.json.gz` in each problem directory, with the selected replay, construction and build receipt.

Effective DRAM traffic is about 1.41 TB/s for #83, 1.26 TB/s for #84 and 1.09 TB/s for #85.
As for #82, further gains would need input reuse across neighbouring outputs (register or shared tiles) or vector transport, which belongs with the shared tiling work in #252.

The original inputs and oracles exist only in device memory. Scratch outputs were kept under `<outputs>/issue-308/` and deleted after the evidence was copied.
