# Live Benchmark & Verification Records

This directory holds the verified, scrubbed live GPU benchmark summaries and raw JSON records produced by KCert's verified compiler (`source_core`, `0` unverified emissions, `0` `ptxas` errors, `0` `(C7515)` warnings, `100%` deterministic `Session.replay()`).

## Result files

| File | Target | Scope | Raw JSON |
| --- | --- | --- | --- |
| [a100_l1_l2.md](a100_l1_l2.md) | `a100@v0` (NVIDIA A100 80GB PCIe) | KernelBench Level 1 (`92` full-shape) & Level 2 (`99` full-shape) vs live `torch.compile` & eager (`default` and `tf32on`, Graph + Events) | [`a100_l1_l2.json`](https://github.com/ut-infraai/kcert/blob/main/docs/results/a100_l1_l2.json) |
| [a100_l3.md](a100_l3.md) | `a100@v0` (NVIDIA A100 80GB PCIe) | KernelBench Level 3 (`50/50` whole models, `100/100` pipelines: `strict` FP32 + `tf32`) vs live `torch.compile` & eager | [`a100_l3.json`](https://github.com/ut-infraai/kcert/blob/main/docs/results/a100_l3.json) |
| [gh200_l1_l2.md](gh200_l1_l2.md) | `h100@v0` (NVIDIA GH200 120GB, `sm_90a`) | KernelBench Level 1 (`92` full-shape) & Level 2 (`99` full-shape) vs live `torch.compile` & eager (`default` and `tf32on`, Graph + Events + Host) | [`gh200_l1_l2.json`](https://github.com/ut-infraai/kcert/blob/main/docs/results/gh200_l1_l2.json) |
| [gh200_l3.md](gh200_l3.md) | `h100@v0` (NVIDIA GH200 120GB, `sm_90a`) | KernelBench Level 3 (`50/50` whole models, `100/100` pipelines: `strict` FP32 + `wgmma` TF32) vs live `torch.compile` & eager | [`gh200_l3.json`](https://github.com/ut-infraai/kcert/blob/main/docs/results/gh200_l3.json) |

For the unified scoreboard across all suites and targets, see [KernelBench results](../project/results.md).

## Hardware & toolchain environment

| Target profile | Device | Architecture | `ptxas` | PyTorch / CUDA |
| --- | --- | --- | --- | --- |
| `a100@v0` | NVIDIA A100 80GB PCIe (300W) | `sm_80` | `12.3.107` (`--fmad=false`) | `2.11.0+cu128` |
| `h100@v0` | NVIDIA GH200 120GB | `sm_90a` | `12.3.107` (`--fmad=false`) | `2.11.0+cu128` |

## Scoring & verification invariants

- **Ratio:** `PyTorch_ms / KCert_ms` (values `> 1.00×` mean KCert is faster).
- **Labels:** **Win (`W`)** `> 1.00×`, **Parity (`P`)** `[0.95×, 1.00×]`, **Loss (`L`)** `< 0.95×`.
- **Precision settings:**
  - `default` / `strict`: PyTorch default (`matmul.allow_tf32=False`, `cudnn.allow_tf32=True` for L1/L2; strict FP32 `allow_tf32=False` for L3).
  - `tf32on` / `tf32` / `wgmma`: both `matmul.allow_tf32=True` and `cudnn.allow_tf32=True`.
- **Full-shape coverage:** `92/100` Level 1 and `99/100` Level 2 problems are timed head-to-head at upstream KernelBench shapes (the remaining `8` L1 problems are small-witness or unmaterialized configs and `L2-015` has no materialized config); all `50/50` Level 3 models (`100` pipelines per target) run end-to-end.
- **Verified-emission assurance:** `0` unverified emissions across all A100 and GH200 stages (including all `11,819` GH200 Level 3 stages recorded in `gh200_l3.json`), `0` CUDA errors, `0` poison-guard failures, `0` read-only buffer mutations, and `0` caller value-premise violations.

## Quantization (`13/13`) & Micro (`3/3`) verification

All `13` quantization pipelines (`awq_dequantize`, `awq_gemv`, `bitnet_ternary`, `torque_awq`, `torque_gptq`, `torque_nf4`) and all `3` microbenchmark pipelines (`increment`, `pointwise_fp32_add`, `transpose_f32`) passed build, `Session.replay()`, `ptxas 12.3.107`, and live GPU execution against their compiled exact serial `source.mlir` references on both A100 and GH200 (`0` CUDA errors, `0` NaN/Inf, `100%` read-only intact):

| Suite | Configs | A100 (`a100@v0`) | GH200 (`h100@v0`) | Correctness vs serial `source.mlir` |
| --- | ---: | --- | --- | --- |
| **Quantization** | `13/13` | `13/13` PASS (`3.0×–81,266×` vs serial) | `13/13` PASS (`1.8×–54,116×` vs serial) | `12/13` bitwise exact + `1/13` `fp16-rounded-dot/v1` (`max_abs = 9.77e-4` = 1 ULP f16) |
| **Micro** | `3/3` | `3/3` PASS (`2.0×–6.2×` vs serial) | `3/3` PASS (`1.8×–1.9×` vs serial) | `3/3` bitwise exact (`max_abs = 0`) |

Live GPU litmus (`runtime/litmus/test_litmus.py`, 2/2), differential conformance (`test/differential/test_gpu_conformance.py`, 7/7), and quantization session tests (`test/session/*quant*`, 7/7) also passed `16/16` on A100.
