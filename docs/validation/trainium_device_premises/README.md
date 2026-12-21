# Trainium (`trn1@v0`) Device Premise Litmus & Anchor Benchmark Suite

This directory contains five ready-to-run NKI Beta 2 hardware litmus and benchmark scripts
validating the NeuronCore v2 (`nc_v2` / `trn1`) device premises enforced by `runtime/target_profiles.json`
and `runtime/backend/neuron_nki.py`.

Every script supports two execution modes:
- **Local dry-run (`--sim`)**: executes against the pure-Python/NumPy NKI Beta 2 functional ISA
  simulator (`test/trainium/nki_isa_sim.py`), enforcing physical `128 x 196608` byte NaN-prefilled
  SBUF, 8-bank PSUM automaton rules, and NCv2 engine port constraints.
- **Live Trainium (`trn1`, default)**: executes directly on an AWS Trainium instance using
  NKI Beta 2 (`nki`, `nki.language`, `nki.isa`) and `neuronx-cc`.

## Scripts

| Script | Device Premise / Scope |
| --- | --- |
| `litmus_nc_matmul_bf16.py` | `nc_matmul`-seeded `accumulate=True`, BF16 subnormals, ragged partial tiles, untransposed stationary negative control |
| `litmus_vector_activation_domains.py` | Scalar `nisa.activation` LUT domain sweeps (`exp`, `tanh`, `silu`, `rsqrt`, `reciprocal`) vs Vector `nisa.reciprocal` wide FP32 range + out-of-range negative control |
| `litmus_sbuf_psum_ports_and_padding.py` | NCv2 engine port bans (Scalar `tensor_copy`, dual-PSUM `tensor_tensor`, GpSimd PSUM), Vector vs Tensor `nc_transpose` on `NaN`/`Inf`, `oob_mode.skip` `0 * NaN` negative control |
| `litmus_multibank_pipeline_and_neff.py` | Explicit-address 8-bank PSUM + 2-stage SBUF double-buffered pipeline validation, execution, and NEFF zero-spill inspection |
| `bench_trn1_anchors.py` | End-to-end `Session` + `lower_tile` numerical accuracy and latency/TFLOPS benchmark for the 4 anchor kernels (`bf16_gemm`, `rmsnorm`, `online_softmax`, `fused_online_sdpa`) |
| `bench_nkibench_trn1.py` | End-to-end `Session` + `lower_tile` NKIBench roofline & 14-task benchmark suite (all 14 official NKIBench tasks + roofline shape sweeps) |

## Running Locally (`--sim`)

```bash
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_nc_matmul_bf16.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_vector_activation_domains.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_sbuf_psum_ports_and_padding.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_multibank_pipeline_and_neff.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/bench_trn1_anchors.py --sim
```

Pass `--out <path.json>` to any script to save the structured JSON report.

## Running Live on AWS Trainium (`trn1`)

Export the pinned strict compiler flags from `trn1@v0` (`runtime/target_profiles.json`) before
launching the scripts on a `trn1` host with AWS Neuron SDK installed:

```bash
export NEURON_CC_FLAGS="--auto-cast=none --target=trn1 --lnc=1"

PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_nc_matmul_bf16.py --out results/litmus1.json
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_vector_activation_domains.py --out results/litmus2.json
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_sbuf_psum_ports_and_padding.py --out results/litmus3.json
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_multibank_pipeline_and_neff.py --out results/litmus4.json
PYTHONPATH=. python3 docs/validation/trainium_device_premises/bench_trn1_anchors.py --out results/bench.json
```
