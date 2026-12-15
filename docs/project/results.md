# KernelBench & Verification Results

This page summarizes live GPU benchmark and verification results for KCert's verified compiler (`source_core`) across **NVIDIA A100 80GB PCIe (`a100@v0`)** and **NVIDIA GH200 120GB (`h100@v0`)** on [KernelBench](https://github.com/ScalingIntelligence/KernelBench) (Levels 1, 2, and 3), Quantization (`13/13`), and Microbenchmarks (`3/3`).

All underlying summaries and scrubbed raw JSON records live in [`docs/results/`](../results/README.md).

## Verification invariants

Every benchmarked pipeline is built and verified through `kcert.Session` with:

- **0 unverified emissions** across all A100 and GH200 stages (including all `11,819` GH200 Level 3 stages recorded in `gh200_l3.json`, across `general`, `proved`, `proved+occupancy-hint`, and `async-sync-proved` emission paths).
- **0 `ptxas 12.3.107` errors** and **0 `(C7515)` warnings** (`--fmad=false`).
- **100% deterministic `Session.replay()`** identity & MLIR match.
- **0 CUDA errors**, **0 poison-guard failures**, **0 read-only buffer mutations**, and **0 caller value-premise violations**.

## How results are scored

- **Baselines:** Interleaved head-to-head against live PyTorch `2.11.0+cu128` eager and warmed `torch.compile` on the same GPU, inputs, and weights.
- **Ratio:** `PyTorch_ms / KCert_ms` (values `> 1.00×` mean KCert is faster).
- **Labels:** **Win (`W`)** `> 1.00×`, **Parity (`P`)** `[0.95×, 1.00×]`, **Loss (`L`)** `< 0.95×`.
- **Precision settings:**
    - **`default` / `strict` (FP32):** PyTorch default (`matmul.allow_tf32=False`, `cudnn.allow_tf32=True` for L1/L2; strict FP32 `allow_tf32=False` for L3).
    - **`tf32on` / `tf32` / `wgmma`:** Both `matmul.allow_tf32=True` and `cudnn.allow_tf32=True` (A100 `mma.sync` TF32; Hopper `wgmma` TF32).
- **Timing scopes:** **CUDA Graph** replay (`Graph`) and resident **CUDA Events** (`Events`), plus synchronized **Host** calls on L3 and GH200.

[Benchmarking methodology](../guides/benchmarking.md) describes the timing protocol and [Numerical correctness](../concepts/numerics.md) explains the proved error bounds.

## KernelBench Levels 1 & 2 (Live vs `torch.compile`)

Full-shape head-to-head runs across `92` Level 1 and `99` Level 2 problems (the remaining `8` L1 problems use reduced/small witness shapes or unmaterialized configs, and `L2-015` has no materialized config):

### NVIDIA A100 80GB PCIe (`a100@v0`)

| Level | Regime | Timing Scope | W / P / L (`W+P`) | Geomean vs `torch.compile` | Median | Geomean vs Eager | Record |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| Level 1 (`n=92`) | `default` | Graph | 60 / 25 / 7 (`85/92`) | **1.417×** | 1.033× | 1.770× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `default` | Events | 65 / 21 / 6 (`86/92`) | **1.438×** | 1.047× | 1.769× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Graph | 65 / 18 / 9 (`83/92`) | **1.401×** | 1.035× | 1.761× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Events | 73 / 10 / 9 (`83/92`) | **1.434×** | 1.080× | 1.764× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Graph | 59 / 32 / 8 (`91/99`) | **1.435×** | 1.079× | 2.023× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Events | 61 / 30 / 8 (`91/99`) | **1.457×** | 1.104× | 2.079× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Graph | 66 / 20 / 13 (`86/99`) | **1.377×** | 1.034× | 1.998× | [a100_l1_l2.md](../results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Events | 78 / 10 / 11 (`88/99`) | **1.424×** | 1.093× | 2.065× | [a100_l1_l2.md](../results/a100_l1_l2.md) |

Against PyTorch eager on A100 Level 2 `default`, KCert achieves **`0` losses** (`76W / 23P / 0L` Events, `2.079×` geomean).

### NVIDIA GH200 120GB (`h100@v0` / `sm_90a`)

| Level | Regime | Timing Scope | W / P / L (`W+P`) | Geomean vs `torch.compile` | Median | Geomean vs Eager | Record |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| Level 1 (`n=92`) | `default` | Graph | 67 / 14 / 11 (`81/92`) | **1.530×** | 1.134× | 1.851× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `default` | Events | 72 / 16 / 4 (`88/92`) | **1.570×** | 1.184× | 1.855× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Graph | 66 / 17 / 9 (`83/92`) | **1.517×** | 1.134× | 1.854× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Events | 78 / 13 / 1 (`91/92`) | **1.593×** | 1.224× | 1.875× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Graph | 52 / 4 / 43 (`56/99`) | **1.298×** | 1.041× | 1.989× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Events | 54 / 3 / 42 (`57/99`) | **1.339×** | 1.067× | 2.047× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Graph | 57 / 21 / 21 (`78/99`) | **1.332×** | 1.044× | 2.166× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Events | 86 / 6 / 7 (`92/99`) | **1.456×** | 1.216× | 2.275× | [gh200_l1_l2.md](../results/gh200_l1_l2.md) |

## KernelBench Level 3: Whole Models (`50/50` Models × 2 Precision Modes)

All `50/50` KernelBench Level 3 whole models (`100` pipelines per target: `strict` FP32 and `tf32`/`wgmma`) execute end-to-end as verified multi-stage pipelines with `0` invalid models, `0` CUDA errors, `0` guard failures, and `0` caller premise violations:

### NVIDIA A100 80GB PCIe (`a100@v0`)

| Comparison | Subset | Timing Scope | W / P / L (`W+P`) | Geomean | Median | Record |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `strict` vs `compile_fp32` | all (`n=50`) | Graph/Ev | 38 / 5 / 7 (`43/50`) | **1.208×** | 1.110× | [a100_l3.md](../results/a100_l3.md) |
| `strict` vs `compile_fp32` | all (`n=50`) | Events | 39 / 5 / 6 (`44/50`) | **1.427×** | 1.360× | [a100_l3.md](../results/a100_l3.md) |
| `strict` vs `eager_fp32` | all (`n=50`) | Graph/Ev | 46 / 1 / 3 (`47/50`) | **1.314×** | 1.175× | [a100_l3.md](../results/a100_l3.md) |
| `tf32` vs `compile_default` | all (`n=50`) | Graph/Ev | 27 / 5 / 18 (`32/50`) | **1.375×** | 1.093× | [a100_l3.md](../results/a100_l3.md) |
| `tf32` vs `compile_default` | all (`n=50`) | Events | 42 / 2 / 6 (`44/50`) | **1.850×** | 1.752× | [a100_l3.md](../results/a100_l3.md) |
| `tf32` vs `compile_tf32` | all (`n=50`) | Graph/Ev | 16 / 5 / 29 (`21/50`) | **1.001×** | 0.926× | [a100_l3.md](../results/a100_l3.md) |
| `tf32` vs `compile_tf32` | all (`n=50`) | Events | 33 / 1 / 16 (`34/50`) | **1.367×** | 1.127× | [a100_l3.md](../results/a100_l3.md) |
| `tf32` vs `eager_tf32` | all (`n=50`) | Events | 44 / 2 / 4 (`46/50`) | **1.790×** | 1.729× | [a100_l3.md](../results/a100_l3.md) |

### NVIDIA GH200 120GB (`h100@v0` / `sm_90a`)

| Comparison | Subset | Timing Scope | W / P / L (`W+P`) | Geomean | Median | Record |
| --- | --- | --- | ---: | ---: | ---: | --- |
| `strict` vs `compile_fp32` | graph (`n=47`) | Graph | 35 / 3 / 9 (`38/47`) | **1.276×** | 1.189× | [gh200_l3.md](../results/gh200_l3.md) |
| `strict` vs `compile_fp32` | all (`n=50`) | Events | 39 / 2 / 9 (`41/50`) | **1.584×** | 1.557× | [gh200_l3.md](../results/gh200_l3.md) |
| `strict` vs `compile_fp32` | all (`n=50`) | Host | 41 / 0 / 9 (`41/50`) | **1.592×** | 1.567× | [gh200_l3.md](../results/gh200_l3.md) |
| `wgmma` vs `compile_tf32` | graph (`n=47`) | Graph | 18 / 2 / 27 (`20/47`) | **1.020×** | 0.922× | [gh200_l3.md](../results/gh200_l3.md) |
| `wgmma` vs `compile_tf32` | all (`n=50`) | Events | 29 / 3 / 18 (`32/50`) | **1.716×** | 1.425× | [gh200_l3.md](../results/gh200_l3.md) |
| `wgmma` vs `compile_tf32` | all (`n=50`) | Host | 33 / 2 / 15 (`35/50`) | **1.733×** | 1.428× | [gh200_l3.md](../results/gh200_l3.md) |

## Quantization (`13/13`) & Microbenchmarks (`3/3`)

Every quantization (`awq_dequantize`, `awq_gemv`, `bitnet_ternary`, `torque_awq`, `torque_gptq`, `torque_nf4`) and microbenchmark (`increment`, `pointwise_fp32_add`, `transpose_f32`) pipeline passes build, replay, and live GPU execution against its compiled serial `source.mlir` reference on both targets:

| Suite | Configs | A100 (`a100@v0`) | GH200 (`h100@v0`) | Correctness vs serial `source.mlir` |
| --- | ---: | --- | --- | --- |
| **Quantization** | `13/13` | `13/13` PASS (`3.0×–81,266×` vs serial) | `13/13` PASS (`1.8×–54,116×` vs serial) | `12/13` bitwise exact + `1/13` `fp16-rounded-dot/v1` (`max_abs = 9.77e-4`) |
| **Micro** | `3/3` | `3/3` PASS (`2.0×–6.2×` vs serial) | `3/3` PASS (`1.8×–1.9×` vs serial) | `3/3` bitwise exact (`max_abs = 0`) |

## Further reading

- [Benchmark records index](../results/README.md): full summaries, raw JSONs, hardware details, and verification gates.
- [Benchmarking methodology](../guides/benchmarking.md): timing scopes, baselines, and acceptance checks.
- [Targets: A100, H100, GH200](../guides/targets.md): target profiles and device premises.
- [Trust boundary](../concepts/trust-boundary.md): what the Rocq proofs cover for a benchmark result.
- [Benchmark suites](https://github.com/ut-infraai/kcert/tree/main/bench): materialized KernelBench (L1, L2, L3), quantization, and microbenchmark pipelines.
