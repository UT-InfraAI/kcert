# Google TPU (`tpu_v5e@v0` & `tpu_v6e@v0`) Device Premise Litmus & Anchor Benchmark Suite

This directory contains four ready-to-run Mosaic / JAX TPU hardware litmus and benchmark scripts
validating the TPU v5e (`tpu_v5e@v0`, `128x128` MXU, `16 MiB` VMEM) and TPU v6e (`tpu_v6e@v0`,
`256x256` MXU, `32 MiB` VMEM) device premises enforced by `runtime/target_profiles.json` and
`runtime/backend/mosaic_tpu.py`.

Every script supports two execution modes:
- **Local dry-run (`--sim`)**: executes against the pure-Python/NumPy physical Mosaic MLIR
  functional simulator (`test/tpu/mosaic_sim.py`), enforcing `16 MiB`/`32 MiB` NaN-prefilled
  VMEM, 8 async DMA semaphores, `128x128`/`256x256` BF16->FP32 MXU rules, `8x128` XLU transpose,
  and VPU `[lo, hi]` domain bounds.
- **Live Google TPU VM (default)**: executes directly on a Cloud TPU v5e or v6e VM using
  JAX / Pallas / Mosaic.

## Scripts

| Script | Device Premise / Scope |
| --- | --- |
| `litmus_tpu_mxu_bf16.py` | `128x128` v5e & `256x256` v6e BF16->FP32 MXU envelope, subnormals, ragged padded tiles, negative controls |
| `litmus_tpu_vpu_approx.py` | VPU `exp`, `tanh`, `rsqrt`, `reciprocal` `[lo, hi]` domain sweeps + out-of-range negative controls |
| `litmus_tpu_vmem_dma_and_xlu.py` | Async DMA semaphore ordering, `0 * NaN` unzeroed VMEM padding negative control, `8x128` bit-exact XLU transpose, VMEM capacity limits |
| `bench_tpu_anchors.py` | Numerical accuracy and latency benchmark of `bf16_gemm`, `rmsnorm`, `online_softmax`, and `fused_online_sdpa` (unified `tile.compile` / `lower_tile` anchors) |

## Running Locally (`--sim`)

```bash
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_mxu_bf16.py --sim
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_vpu_approx.py --sim
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_vmem_dma_and_xlu.py --sim
PYTHONPATH=. python3 docs/validation/tpu_device_premises/bench_tpu_anchors.py --sim
```

Pass `--arch tpu_v6e` to run the `256x256` MXU / `32 MiB` VMEM profile, and `--out <path.json>`
to save the structured JSON report.

## Running Live on a Google Cloud TPU VM

On a TPU v5e or v6e host with `jax[tpu]` installed:

```bash
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_mxu_bf16.py --arch tpu_v5e --out results/litmus_mxu.json
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_vpu_approx.py --arch tpu_v5e --out results/litmus_vpu.json
PYTHONPATH=. python3 docs/validation/tpu_device_premises/litmus_tpu_vmem_dma_and_xlu.py --arch tpu_v5e --out results/litmus_vmem_xlu.json
PYTHONPATH=. python3 docs/validation/tpu_device_premises/bench_tpu_anchors.py --arch tpu_v5e --out results/bench_anchors.json
```
