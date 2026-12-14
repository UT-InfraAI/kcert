# KernelBench Results

This page is the repository summary for KCert's live GPU KernelBench, Quantization, and Microbenchmark results.
For the rendered documentation page, see [project/results.md](project/results.md).
For per-problem breakdowns, verification gates, and raw scrubbed JSON records, see [results/README.md](results/README.md).

## Verification Invariants

All results below were produced by KCert's verified compiler (`source_core`) on live GPUs with PyTorch `2.11.0+cu128` and `ptxas 12.3.107` (`--fmad=false`):

- **0 unverified emissions** across all A100 and GH200 stages (including all `11,854` GH200 Level 3 stages recorded in `docs/results/gh200_l3.json`).
- **0 `ptxas` errors**, **0 `(C7515)` warnings**, **100% deterministic `Session.replay()`**.
- **0 CUDA errors**, **0 poison-guard failures**, **0 read-only buffer mutations**, **0 caller value-premise violations**.
- **Scoring rule:** `ratio = PyTorch_ms / KCert_ms` (`> 1.00×` = Win `W`, `[0.95×, 1.00×]` = Parity `P`, `< 0.95×` = Loss `L`).

## Live Scoreboard vs `torch.compile`

### NVIDIA A100 80GB PCIe (`a100@v0`)

| Suite | Regime | Scope | W / P / L (`W+P`) | Geomean vs `compile` | Median | Geomean vs Eager | Details |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| Level 1 (`n=92`) | `default` | Graph | 60 / 25 / 7 (`85/92`) | **1.417×** | 1.033× | 1.770× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `default` | Events | 65 / 21 / 6 (`86/92`) | **1.438×** | 1.047× | 1.769× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Graph | 65 / 18 / 9 (`83/92`) | **1.401×** | 1.035× | 1.761× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Events | 73 / 10 / 9 (`83/92`) | **1.434×** | 1.080× | 1.764× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Graph | 59 / 32 / 8 (`91/99`) | **1.435×** | 1.079× | 2.023× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Events | 61 / 30 / 8 (`91/99`) | **1.457×** | 1.104× | 2.079× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Graph | 66 / 20 / 13 (`86/99`) | **1.377×** | 1.034× | 1.998× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Events | 78 / 10 / 11 (`88/99`) | **1.424×** | 1.093× | 2.065× | [results/a100_l1_l2.md](results/a100_l1_l2.md) |
| Level 3 (`n=50`) | `strict` vs `compile_fp32` | Graph/Ev | 38 / 5 / 7 (`43/50`) | **1.208×** | 1.110× | 1.314× | [results/a100_l3.md](results/a100_l3.md) |
| Level 3 (`n=50`) | `strict` vs `compile_fp32` | Events | 39 / 5 / 6 (`44/50`) | **1.427×** | 1.360× | 1.587× | [results/a100_l3.md](results/a100_l3.md) |
| Level 3 (`n=50`) | `tf32` vs `compile_default` | Events | 42 / 1 / 7 (`43/50`) | **1.798×** | 1.721× | — | [results/a100_l3.md](results/a100_l3.md) |
| Level 3 (`n=50`) | `tf32` vs `compile_tf32` | Graph/Ev | 16 / 3 / 31 (`19/50`) | **0.974×** | 0.907× | 1.297× | [results/a100_l3.md](results/a100_l3.md) |
| Level 3 (`n=50`) | `tf32` vs `compile_tf32` | Events | 32 / 2 / 16 (`34/50`) | **1.337×** | 1.113× | 1.761× | [results/a100_l3.md](results/a100_l3.md) |

### NVIDIA GH200 120GB (`h100@v0` / `sm_90a`)

| Suite | Regime | Scope | W / P / L (`W+P`) | Geomean vs `compile` | Median | Geomean vs Eager | Details |
| --- | --- | --- | ---: | ---: | ---: | ---: | --- |
| Level 1 (`n=92`) | `default` | Graph | 67 / 14 / 11 (`81/92`) | **1.530×** | 1.134× | 1.851× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `default` | Events | 72 / 16 / 4 (`88/92`) | **1.570×** | 1.184× | 1.855× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Graph | 66 / 17 / 9 (`83/92`) | **1.517×** | 1.134× | 1.854× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 1 (`n=92`) | `tf32on` | Events | 78 / 13 / 1 (`91/92`) | **1.593×** | 1.224× | 1.875× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Graph | 52 / 4 / 43 (`56/99`) | **1.298×** | 1.041× | 1.989× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `default` | Events | 54 / 3 / 42 (`57/99`) | **1.339×** | 1.067× | 2.047× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Graph | 57 / 21 / 21 (`78/99`) | **1.332×** | 1.044× | 2.166× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 2 (`n=99`) | `tf32on` | Events | 86 / 6 / 7 (`92/99`) | **1.456×** | 1.216× | 2.275× | [results/gh200_l1_l2.md](results/gh200_l1_l2.md) |
| Level 3 (`n=47`) | `strict` vs `compile_fp32` | Graph | 35 / 3 / 9 (`38/47`) | **1.276×** | 1.189× | — | [results/gh200_l3.md](results/gh200_l3.md) |
| Level 3 (`n=50`) | `strict` vs `compile_fp32` | Events | 39 / 2 / 9 (`41/50`) | **1.584×** | 1.557× | — | [results/gh200_l3.md](results/gh200_l3.md) |
| Level 3 (`n=47`) | `wgmma` vs `compile_tf32` | Graph | 17 / 2 / 28 (`19/47`) | **0.990×** | 0.906× | — | [results/gh200_l3.md](results/gh200_l3.md) |
| Level 3 (`n=50`) | `wgmma` vs `compile_tf32` | Events | 29 / 2 / 19 (`31/50`) | **1.665×** | 1.418× | — | [results/gh200_l3.md](results/gh200_l3.md) |

## Quantization & Microbenchmarks

- **Quantization (`13/13` PASS on both A100 and GH200):** `awq_dequantize`, `awq_gemv`, `bitnet_ternary`, `torque_awq`, `torque_gptq`, `torque_nf4` (`12/13` bitwise exact + `1/13` `fp16-rounded-dot/v1` `max_abs = 9.77e-4` vs exact serial `source.mlir`).
- **Micro (`3/3` PASS on both A100 and GH200):** `increment`, `pointwise_fp32_add`, `transpose_f32` (`3/3` bitwise exact vs serial `source.mlir`).
- See [results/README.md](results/README.md) for full details and raw JSON links.
