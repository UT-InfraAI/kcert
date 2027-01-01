# Trainium (`trn1@v0` / `trn2@v0`) Device Premise Litmus & Anchor Benchmark Suite

This directory contains NKI Beta 2 hardware litmus and benchmark scripts
validating the NeuronCore v2 (`nc_v2` / `trn1`) and NeuronCore v3 (`nc_v3` / `trn2`)
device premises enforced by `runtime/target_profiles.json` and `runtime/backend/neuron_nki.py`.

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
| `litmus_trn2_lnc2_and_fp8.py` | Trainium2 (`trn2` / `nc_v3`) LNC=2 sharding and FP8 device premise checks |
| `bench_trn1_anchors.py` | Numerical accuracy and latency/TFLOPS benchmark for the 4 anchor kernels (`bf16_gemm`, `rmsnorm`, `online_softmax`, `fused_online_sdpa`), compiled end-to-end via `kcert.tile.compile/v1` (`NkiAtomicPrinter.v`) |
| `bench_nkibench_trn1.py` | NKIBench-aligned Trainium roofline & 14-task benchmark suite, compiled end-to-end via `kcert.tile.compile/v1` (`NkiAtomicPrinter.v`) |

## Recorded Hardware Results & Emitter Provenance

> **Important provenance note (pre-cutover baselines vs. `kcert.tile.compile/v1`):**
> All four `trn1_*results.json` files committed in this directory were captured on live AWS
> `trn1.2xlarge` hardware **before** PR #38 (commit `b8bf540`) cut Trainium over to the
> unified proved tile compiler (`kcert.tile.compile/v1` / `NkiAtomicPrinter.v`) and deleted
> the legacy Trainium emitters (`src/emit/TrainiumNkiPrinter.v`,
> `src/numerics/output/TrnNativeRefinement.v`).
>
> Both `bench_trn1_anchors.py` and `bench_nkibench_trn1.py` have since been updated to compile
> end-to-end from sequential `scf.for` MLIR through `kcert.tile.compile/v1` and verified
> locally under `--sim`, while **live `trn1` hardware re-benchmarking of `kcert.tile.compile/v1`
> is pending**. The four recorded JSON files are kept strictly as historical pre-cutover
> baselines (and, for `trn1_live_results.json`'s `litmus_suite`, emitter-independent NCv2
> hardware-premise measurements):

| File | Origin Commit / PR | Emitter / Source | Current Status |
| --- | --- | --- | --- |
| `trn1_live_results.json` | `6983b23` (PR #23, 2026-12-18) | `litmus_suite`: standalone NCv2 litmus scripts (emitter-independent). `exact_coq_emitted_artifacts` & `nki_bench_sweep_single_nc`: **pre-cutover** `TrainiumNkiPrinter.v` / `TrnNativeRefinement.v` (deleted in PR #38 / `b8bf540`). | Hardware litmus valid; emitted-kernel measurements are pre-cutover legacy baseline (`kcert.tile.compile/v1` live re-run pending). |
| `trn1_nkibench_results.json` | `6182f1a` (PR #27, 2026-12-18) | **Pre-cutover** `TrainiumNkiPrinter.v` / legacy `bench_nkibench_trn1.py` (deleted/replaced in PR #38 / `b8bf540`). | Historical pre-cutover baseline (`kcert.tile.compile/v1` live re-run pending). |
| `trn1_nkibench_official14_results.json` | `6182f1a` (PR #27, 2026-12-18) | **Pre-cutover** `TrainiumNkiPrinter.v` / legacy 14-task Genghan/NKIBench suite (deleted/replaced in PR #38 / `b8bf540`). | Historical pre-cutover baseline (`kcert.tile.compile/v1` live re-run pending). |
| `trn1_nkibench_explorer_14_results.json` | `6c39a4e` (PR #29, 2026-12-20) | **Pre-cutover** Roofline V2 `TrainiumNkiPrinter.v` / `TrnNativeRefinement.v` profiled with `neuron-explorer 2.34.0` (emitters deleted in PR #38 / `b8bf540`). | Historical pre-cutover baseline (`kcert.tile.compile/v1` live re-run pending). |

## Running Locally (`--sim`)

```bash
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_nc_matmul_bf16.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_vector_activation_domains.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_sbuf_psum_ports_and_padding.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/litmus_multibank_pipeline_and_neff.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/bench_trn1_anchors.py --sim
PYTHONPATH=. python3 docs/validation/trainium_device_premises/bench_nkibench_trn1.py --sim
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
PYTHONPATH=. python3 docs/validation/trainium_device_premises/bench_nkibench_trn1.py --out results/nkibench.json
```
